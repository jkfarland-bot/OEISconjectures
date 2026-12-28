import os, sys, importlib.util
OUT = sys.argv[1]
REPO = "https://github.com/jkfarland-bot/OEISconjectures"
PRE = r"""\documentclass[11pt]{amsart}
\usepackage[margin=1.1in]{geometry}
\usepackage{amsmath,amssymb,amsthm}
\usepackage{lmodern}
\usepackage[T1]{fontenc}
\usepackage{microtype}
\usepackage{url}
\usepackage[hidelinks]{hyperref}
\newtheorem{theorem}{Theorem}
\newtheorem{lemma}[theorem]{Lemma}
\newtheorem{proposition}[theorem]{Proposition}
\newtheorem{corollary}[theorem]{Corollary}
\theoremstyle{definition}
\newtheorem{hypothesis}{Hypothesis}
\newtheorem*{conjecture}{Conjecture}
\theoremstyle{remark}
\newtheorem*{remark}{Remark}
\DeclareMathOperator{\lpf}{lpf}
\newcommand{\N}{\mathbb{N}}
\newcommand{\Z}{\mathbb{Z}}
\newcommand{\R}{\mathbb{R}}
\setlength{\emergencystretch}{3em}
"""
COMMON_REFS = r"""
\bibitem{OEIS} OEIS Foundation Inc., \emph{The On-Line Encyclopedia of Integer Sequences}, \url{https://oeis.org}.
\bibitem{Lean} L.~de Moura and S.~Ullrich, \emph{The Lean 4 theorem prover and programming language}, in: Automated Deduction -- CADE 28, Lecture Notes in Comput. Sci. 12699, Springer, 2021, 625--635.
\bibitem{Mathlib} The mathlib Community, \emph{The Lean mathematical library}, in: Proceedings of CPP 2020, ACM, 2020, 367--381.
\bibitem{Repo} J.~S.~Farland, \emph{OEISconjectures: Lean formalizations of settled OEIS conjectures}, \url{""" + REPO + r"""}, version v1.0.0, doi:\nolinkurl{10.5281/zenodo.25704921}.
"""
def lean_section(p):
    hyps = p.get("hyps", "")
    word = p.get("hypword", "published estimate")
    if hyps and p.get("hyps_plural"):
        hyptext = (r"""
The proof uses the following """ + word + r"""s. They are stated in Lean as named hypotheses of type \texttt{Prop}, never as axioms, so every theorem that relies on them carries them as explicit assumptions.
""" + hyps)
    elif hyps:
        hyptext = (r"""
The proof uses the following """ + word + r""". It is stated in Lean as a named hypothesis of type \texttt{Prop}, never as an axiom, so every theorem that relies on it carries it as an explicit assumption.
""" + hyps)
    else:
        hyptext = r"""
The formal proof uses no hypotheses."""
    return r"""
\section{Formal verification}
The results of this note are formalized in Lean~4~\cite{Lean} with Mathlib~\cite{Mathlib} (Lean \texttt{v4.38.0-rc2}, Mathlib commit \texttt{e7d43ba}) in the repository~\cite{Repo}, file \texttt{OEISConjectures/""" + p["file"] + r""".lean}. The main theorem""" + ("s are" if p.get("thms_plural") else " is") + r""" """ + p["thms"] + r""".
""" + hyptext + r"""

\noindent\emph{Trust base.} """ + p["trust"] + r"""
The command \texttt{\#print axioms} confirms this. The repository builds with \texttt{lake build}, contains no \texttt{sorry}, and is checked by continuous integration.
"""
def ai_check(p):
    """The sentence on what Lean checks, matched to the note's hypotheses and native_decide uses."""
    s = r"it is checked mechanically by Lean"
    s += r", relative to the hypotheses stated in Section~\ref{sec:lean}." if p.get("hyps") else "."
    if r"native\_decide" in p.get("trust", ""):
        s += r" The Lean kernel checks every step, except the finite computations evaluated by \texttt{native\_decide} that are listed there, which rely on Lean's compiler."
    else:
        s += r" The Lean kernel checks every step."
    return s + p.get("ai_extra", "")
import re as _re
def _autocite(body, refs):
    for a in _re.findall(r"\\bibitem\{(A\d{6})\}", refs):
        if _re.search(r"\\cite\{[^}]*" + a, body):
            continue
        for m in _re.finditer(r"(?<![\w{])" + a + r"(?![\d}~])", body):
            pre = body[:m.start()]
            if pre.count("$") % 2 == 0 and pre.count(r"\[") == pre.count(r"\]"):
                body = body[:m.end()] + r"~\cite{" + a + "}" + body[m.end():]
                break
    return body
def render(p):
    p = dict(p); p["body"] = _autocite(p["body"], p.get("refs", ""))
    s = PRE + r"""
\title[""" + "OEIS " + p["name"].replace("_", " and ") + r"""]{""" + p["title"] + r"""}
\author{Joseph S. Farland}
\address{Independent researcher}
\urladdr{https://orcid.org/0009-0007-6809-804X}
\date{""" + p.get("date", "27 December 2026") + r"""}
\subjclass[2020]{""" + p["msc"] + r"""}
\keywords{""" + p["kw"] + r""", OEIS, Lean, formal verification}
\begin{document}
\begin{abstract}
""" + p["abstract"].strip() + r"""
\end{abstract}
\maketitle
""" + p["body"] + lean_section(p) + r"""
\section*{Statement on the use of AI}
The proof in this note was found, and the note and its Lean formalization were written, with substantial assistance from Claude, an AI system developed by Anthropic. The author takes responsibility for the content. The correctness of the main results does not rest on the AI system: """ + ai_check(p) + r"""

\nocite{OEIS}
\begin{thebibliography}{99}
""" + p.get("refs", "") + COMMON_REFS + r"""
\end{thebibliography}
\end{document}
"""
    return s.replace(r"\section{Formal verification}", r"\section{Formal verification}\label{sec:lean}")
os.makedirs(OUT, exist_ok=True)
import glob
for f in sorted(glob.glob(os.path.join(os.path.dirname(__file__), "p_*.py"))):
    spec = importlib.util.spec_from_file_location("m", f); m = importlib.util.module_from_spec(spec); spec.loader.exec_module(m)
    for p in m.PAPERS:
        open(os.path.join(OUT, p["name"] + ".tex"), "w").write(render(p))
        print(p["name"])
