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
\bibitem{Repo} J.~S.~Farland, \emph{OEISconjectures: Lean formalizations of settled OEIS conjectures}, \url{""" + REPO + r"""}.
"""
def lean_section(p):
    hyps = p.get("hyps", "")
    hyptext = (r"""
The proof uses the following published estimate""" + ("s" if p.get("hyps_plural") else "") + r""", stated in Lean as named hypotheses of type \texttt{Prop} (never as axioms), so that every theorem that relies on them carries them as explicit assumptions:
""" + hyps) if hyps else r"""
The proof uses no hypotheses beyond the Lean kernel and the standard axioms."""
    return r"""
\section{Formal verification}
The results of this note are formalized in Lean~4~\cite{Lean} with Mathlib~\cite{Mathlib} (Lean \texttt{v4.38.0-rc2}, Mathlib commit \texttt{e7d43ba}) in the repository~\cite{Repo}, file \texttt{OEISConjectures/""" + p["file"] + r""".lean}. The main theorem""" + ("s are" if p.get("thms_plural") else " is") + r""" """ + p["thms"] + r""".
""" + hyptext + r"""

\noindent\emph{Trust base.} """ + p["trust"] + r"""
The command \texttt{\#print axioms} confirms this. The repository builds with \texttt{lake build}, contains no \texttt{sorry}, and is checked by continuous integration.
"""
def render(p):
    s = PRE + r"""
\title[""" + "OEIS " + p["name"].replace("_", " and ") + r"""]{""" + p["title"] + r"""}
\author{Joseph S. Farland}
\address{Independent researcher}
\urladdr{https://orcid.org/0009-0007-6809-804X}
\date{26 December 2026}
\subjclass[2020]{""" + p["msc"] + r"""}
\keywords{""" + p["kw"] + r""", OEIS, Lean, formal verification}
\begin{document}
\begin{abstract}
""" + p["abstract"].strip() + r"""
\end{abstract}
\maketitle
""" + p["body"] + lean_section(p) + r"""
\section*{Statement on the use of AI}
The proof in this note was found, and the note and its Lean formalization were written, with substantial assistance from Claude, an AI system developed by Anthropic. The author takes responsibility for the content. The correctness of the main results does not rest on the AI system: it is checked mechanically by the Lean kernel, relative to the hypotheses stated in Section~\ref{sec:lean}.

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
