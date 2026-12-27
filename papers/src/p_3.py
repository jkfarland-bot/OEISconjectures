import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from refs import *
STD = "Standard axioms only (\\texttt{propext}, \\texttt{Classical.choice}, \\texttt{Quot.sound})"
PAPERS = []

PAPERS.append(dict(name="A056737_A382485", file="A056737", msc="11N37, 11N05", date="27 December 2026",
 kw="average order, divisors near the square root, Riemann zeta function",
 title=r"Average orders $\zeta(2)\,n/\log n$ and $\zeta(3)\,n/\log n$: the constants in Tooth's conjectures for OEIS A056737 and A382485",
 abstract=r"""Let $d(n)$ be the largest divisor of $n$ with $d(n)^2\le n$. OEIS A056737 is $n/d(n)-d(n)$ and OEIS A382485 is $\lceil n/d(n)^2\rceil$. C.~Tooth conjectured in 2025 that these have average order $k\,n/\log n$ with $k\approx1.7$ and $k\approx1.2$. We show that $k=\zeta(2)=\pi^2/6$ and $k=\zeta(3)$ respectively. The analytic input is the prime number theorem, which we use in the form $\sum_{p\le x}p\sim x^2/(2\log x)$. The proofs, including the deduction of this form from the prime number theorem in Mathlib, are formalized in Lean~4 with no hypotheses beyond Lean's standard axioms.""",
 body=r"""
\section{Introduction}
For $n\ge1$ let $d(n)$ be the largest divisor of $n$ with $d(n)^2\le n$, and $e(n)=n/d(n)$, so $e(n)$ is the least divisor $\ge\sqrt n$. Two OEIS entries are built from this pair:
\begin{itemize}
\item A056737~\cite{A056737}: the least $m\ge0$ with $n=k(k+m)$ for some $k\ge1$; thus $a_1(n)=e(n)-d(n)$.
\item A382485~\cite{A382485}: $a_2(n)=\lceil n/d(n)^2\rceil=\lceil e(n)/d(n)\rceil$.
\end{itemize}
Both entries record a conjecture of C.~Tooth (March 2025): $a_i(n)$ has average order $k_i\,n/\log n$, with $k_1\approx1.7$ and $k_2\approx1.2$. We determine the constants. In the form $\sum_{n\le N}a(n)\sim k\,N^2/(2\log N)$ (which is what ``average order $kn/\log n$'' means), we prove:
\begin{theorem}\label{thm:main} As $N\to\infty$,
\[ \sum_{n\le N}a_1(n)\sim\zeta(2)\,\frac{N^2}{2\log N},\qquad \sum_{n\le N}a_2(n)\sim\zeta(3)\,\frac{N^2}{2\log N}. \]
\end{theorem}
So $k_1=\pi^2/6=1.6449\ldots$ and $k_2=\zeta(3)=1.2020\ldots$, consistent with the numerical values in the entries.
The analytic input is the following classical consequence of the prime number theorem.
\begin{proposition}[prime number theorem, prime-sum form]\label{prop:PNT} $S(x)=\sum_{p\le x}p$ satisfies $S(x)\sim x^2/(2\log x)$ as $x\to\infty$. \end{proposition}
\begin{proof} We use $\pi(x)\sim x/\log x$, which is in Mathlib. For fixed $c>0$ this gives $\pi(cx)\log x/x\to c$, since $\log(cx)\sim\log x$. Fix $K\ge1$ and cut $(0,x]$ into the blocks $(jx/K,(j+1)x/K]$, $0\le j<K$. A prime in the $j$th block lies between the block's endpoints, so with $\Delta_j=\pi((j+1)x/K)-\pi(jx/K)$,
\[ \sum_{j<K}\frac{jx}{K}\,\Delta_j\ \le\ S(x)\ \le\ \sum_{j<K}\frac{(j+1)x}{K}\,\Delta_j. \]
Multiply by $2\log x/x^2$. Each $\Delta_j\log x/x$ tends to $1/K$, so the two sides tend to $\sum_{j<K}2j/K^2=1-1/K$ and $\sum_{j<K}2(j+1)/K^2=1+1/K$. Hence $\liminf$ and $\limsup$ of $S(x)\cdot2\log x/x^2$ lie in $[1-1/K,1+1/K]$ for every $K$. \end{proof}

\section{Proof}
Write $d=d(n)$ and $e=e(n)$.
\begin{lemma}[dichotomy]\label{lem:dich} Either $e$ is a prime with $e>d$, or $n\le d^4$. \end{lemma}
\begin{proof} If $e=d$ then $n=d^2\le d^4$. Otherwise $e>d$; suppose $e$ is not prime, and write $e=qr$ with $1<q\le r$. If $r>\sqrt n$, then $dq=n/r<\sqrt n$ is a divisor of $n$ below $\sqrt n$ and larger than $d$, contradicting the choice of $d$. So $r\le\sqrt n$, hence $q\le r\le d$ (as $q,r$ are divisors of $n$ that are at most $\sqrt n$), and $n=dqr\le d^3\le d^4$. \end{proof}
\emph{Second case is negligible.} If $n\le d^4$ then $d\ge n^{1/4}$, so $a_1(n)\le e=n/d\le n^{3/4}$ and $a_2(n)\le n^{1/2}+1$. These sum to $O(N^{7/4})=o(N^2/\log N)$.

\emph{First case.} If $e=p$ is a prime with $p>d$, put $c=d$. Then $n=cp$ with $c<p$, and conversely every such product has $d(n)=c$, $e(n)=p$. Here $a_1(n)=p-c$ and $a_2(n)=\lceil p/c\rceil$. Hence, up to the negligible part,
\[ \sum_{n\le N}a_1(n)\approx\sum_{c\ge1}\ \sum_{c<p\le N/c}(p-c),\qquad \sum_{n\le N}a_2(n)\approx\sum_{c\ge1}\ \sum_{c<p\le N/c}\Bigl\lceil\frac pc\Bigr\rceil. \]
Since $c<p\le N/c$, only $c<\sqrt N$ occur. The terms $-c$ and the rounding $\lceil p/c\rceil-p/c\in[0,1)$ contribute $O\bigl(\sum_{c<\sqrt N}c\,\pi(N/c)\bigr)=O(N^{3/2})$ and $O(N\log N)$ respectively. The main terms are $\sum_{c<\sqrt N} c^{-\beta}S(N/c)$ with $\beta=0$ and $\beta=1$ (the lower limit $p>c$ removes $O(c^2)$ for each $c$, which sums to $O(N^{3/2})$).

\emph{Summation over $c$.} Fix $C$. For each $c\le C$, Proposition~\ref{prop:PNT} gives $S(N/c)\sim (N/c)^2/(2\log N)$, since $\log(N/c)\sim\log N$. So $\sum_{c\le C}c^{-\beta}S(N/c)\sim\bigl(\sum_{c\le C}c^{-2-\beta}\bigr)N^2/(2\log N)$. For the tail $C<c<\sqrt N$ we have $N/c>\sqrt N$, so Proposition~\ref{prop:PNT} gives $S(N/c)\ll (N/c)^2/\log(N/c)\le 2(N/c)^2/\log N$ uniformly, and therefore $\sum_{C<c<\sqrt N}c^{-\beta}S(N/c)\ll C^{-1}N^2/\log N$. Letting $N\to\infty$ and then $C\to\infty$ gives the constants $\sum_c c^{-2}=\zeta(2)$ and $\sum_c c^{-3}=\zeta(3)$. \qed

\begin{remark} The proof shows that the dominant $n$ are those of the form $cp$ with $c$ bounded and $p$ prime. The same argument applies to $g(n)=e(n)\,\psi(d(n))$ for any bounded $\psi\ge0$, giving average order $\bigl(\sum_c\psi(c)c^{-2}\bigr)\,n/\log n$; $a_1$ and $a_2$ are of this form up to lower-order terms, with $\psi(c)=1$ and $\psi(c)=1/c$. This general form is not formalized. \end{remark}
""",
 thms_plural=True,
 thms=r"\texttt{a056737\_average} (limit $\pi^2/6$) and \texttt{a382485\_average} (limit $\sum_{c\ge1}c^{-3}$, identified with $\zeta(3)$ by \texttt{tsum\_eq\_zeta\_three}), both in namespace \texttt{A056737}; the dichotomy is \texttt{dichotomy}, and Proposition~\ref{prop:PNT} is \texttt{primeSumPNT}, proved from Mathlib's \texttt{Nat.isEquivalent\_primeCounting} by the block squeeze above. A data check against the first terms of A056737 is included (by \texttt{decide +kernel})",
 hyps="",
 trust=STD + ".",
 refs=oeis("A056737") + "\n" + oeis("A382485")))

PAPERS.append(dict(name="A071561", file="A071561", msc="11N25, 11N37",
 kw="middle divisors, multiplication table, natural density",
 title=r"Numbers without middle divisors have density one: the conjectured limit $4/3$ in OEIS A071561 is false",
 abstract=r"""OEIS A071561 lists the numbers $k$ having no divisor $d$ with $\sqrt{k/2}\le d<\sqrt{2k}$. A conjecture recorded in the entry states that $a(n)/n\to4/3$. We show that $a(n)/n\to1$, so the conjecture is false. The proof reduces to the theorem of Erd\H{o}s (with the exact order due to Ford) that the $N\times N$ multiplication table has $o(N^2)$ distinct entries. The proof is formalized in Lean~4, with that theorem as a named hypothesis.""",
 body=r"""
\section{Introduction}
A \emph{middle divisor} of $k$ is a divisor $d$ with $\sqrt{k/2}\le d<\sqrt{2k}$. OEIS A071561~\cite{A071561} (R.~G.~Wilson~v, 2002) lists the numbers $k\ge1$ with no middle divisor; its $n$-th term is $a(n)$. The entry records, as an unsigned comment, the conjecture
\begin{conjecture} $\lim_{n\to\infty}a(n)/n=4/3$. \end{conjecture}
A.~Eldar noted in 2024 that the data suggest a smaller limit. We show that the limit is $1$.
\begin{theorem}\label{thm:main} Assume Hypothesis~\ref{hyp:E}. Then $a(n)/n\to1$. In particular the limit is not $4/3$. \end{theorem}
\begin{hypothesis}[Erd\H{o}s~\cite{Erdos55}, Ford~\cite{Ford08}]\label{hyp:E} The number of distinct products $ab$ with $1\le a,b\le N$ is $o(N^2)$. \end{hypothesis}
Ford determined the exact order, $N^2/\bigl((\log N)^{\delta}(\log\log N)^{3/2}\bigr)$ with $\delta=1-\frac{1+\log\log2}{\log 2}$; we only need $o(N^2)$.

\section{Proof}
Let $x\ge1$ and let $k\le x$ have a middle divisor $d$; put $e=k/d$. The condition $\sqrt{k/2}\le d<\sqrt{2k}$ gives $d^2<2k\le2x$ and $e^2=k^2/d^2\le 2k\le2x$. So $k=de$ is an entry of the multiplication table of size $M=\lfloor\sqrt{2x}\rfloor$. By Hypothesis~\ref{hyp:E} there are $o(M^2)=o(x)$ such $k$. Hence the counting function of A071561 satisfies $\#\{n:a(n)\le x\}=x-o(x)$, and inverting, $a(n)=n+o(n)$. \qed

\begin{remark} The convergence is slow: by Ford's theorem the proportion of $k\le x$ with a middle divisor decays only like a power of $\log x$ (times a power of $\log\log x$), which explains why the computed values of $a(n)/n$ stay visibly above $1$ and why a limit such as $4/3$ looked plausible from the data. \end{remark}
""",
 thms_plural=True,
 thms=r"\texttt{A071561.tendsto\_a\_div (hE : ErdosMultTable)}: $a(n)/n\to1$, and \texttt{A071561.limit\_ne}: the limit is not $4/3$",
 hyps=r"""\begin{itemize}\item \texttt{ErdosMultTable}: $\#\{ab: a,b\le N\}/N^2\to0$ (Hypothesis~\ref{hyp:E}).\end{itemize}""",
 trust=STD + r" and the named hypothesis.",
 refs=oeis("A071561","Numbers k without a middle divisor") + "\n" + r"\bibitem{Erdos55} P.~Erd\H{o}s, \emph{Some remarks on number theory}, Riveon Lematematika \textbf{9} (1955), 45--48 (in Hebrew)." + "\n" + r"\bibitem{Ford08} K.~Ford, \emph{The distribution of integers with a divisor in a given interval}, Ann. of Math. (2) \textbf{168} (2008), 367--433."))

PAPERS.append(dict(name="A208895", file="A208895", msc="11D79, 11A25",
 kw="quadratic congruences, Jordan totient",
 title=r"Neri's formula for the number of solutions of $x^2+y^2+z^2+t^2\equiv1\pmod n$ (OEIS A208895)",
 abstract=r"""OEIS A208895 counts the solutions of $x^2+y^2+z^2+t^2\equiv1\pmod n$. G.~Neri conjectured in 2018 that $a(n)=\frac n3\sum_{d\mid 2n}d^2\mu(2n/d)$, that is $a(n)=nJ_2(2n)/3$ with $J_2$ the Jordan totient. We show that this follows from L.~T\'oth's formula $a(n)=n^3\prod_{p\mid n,\,p\text{ odd}}(1-p^{-2})$, which is recorded in the entry. The derivation is short; we record it with a Lean~4 formalization, taking T\'oth's theorem as a named hypothesis.""",
 body=r"""
\section{Introduction}
Let $a(n)$ be the number of $(x,y,z,t)\in(\Z/n\Z)^4$ with $x^2+y^2+z^2+t^2\equiv1\pmod n$ (OEIS A208895~\cite{A208895}). The entry records the conjecture (G.~Neri, 2018)
\begin{conjecture} $a(n)=\dfrac n3\displaystyle\sum_{d\mid 2n}d^2\,\mu(2n/d)$, i.e.\ $a(n)=\dfrac{n\,J_2(2n)}{3}$. \end{conjecture}
Here $J_2=\mathrm{id}^2*\mu$ is the Jordan totient. The entry also records a proved formula, due to L.~T\'oth~\cite[Corollary~43]{Toth}, in the multiplicative form given by A.~Eldar and P.~Bala.
\begin{hypothesis}[T\'oth~{\cite[Corollary~43]{Toth}}]\label{hyp:T} For $n\ge1$, $a(n)=n^3\prod_{p\mid n,\ p\ \mathrm{odd}}\bigl(1-p^{-2}\bigr)$. \end{hypothesis}
\begin{theorem}\label{thm:main} Assume Hypothesis~\ref{hyp:T}. Then for $n\ge1$, $a(n)=\frac n3\sum_{d\mid 2n}d^2\mu(2n/d)$. \end{theorem}
The conjecture is thus a direct consequence of a formula already in the entry. We include it for completeness, since the entry still lists it as a conjecture.

\section{Proof}
The function $J_2=\mathrm{id}^2*\mu$ is multiplicative, and $J_2(p^k)=p^{2k}-p^{2k-2}=p^{2k}(1-p^{-2})$ for $k\ge1$. Hence $J_2(m)=m^2\prod_{p\mid m}(1-p^{-2})$. For $m=2n$, the prime $2$ always divides $m$, so
\[ J_2(2n)=4n^2\cdot\Bigl(1-\frac14\Bigr)\prod_{p\mid n,\ p\ \mathrm{odd}}\Bigl(1-\frac1{p^2}\Bigr)=3n^2\prod_{p\mid n,\ p\ \mathrm{odd}}\Bigl(1-\frac1{p^2}\Bigr). \]
Therefore $nJ_2(2n)/3=n^3\prod_{p\mid n,\,p\text{ odd}}(1-p^{-2})=a(n)$ by Hypothesis~\ref{hyp:T}. \qed
""",
 hypword="published theorem",
 thms=r"\texttt{A208895.neri (hT : TothFormula)}, with the auxiliary identities \texttt{J\_eq\_G} ($J_2(m)=m^2\prod_{p\mid m}(1-p^{-2})$) and \texttt{neri\_identity}",
 hyps=r"""\begin{itemize}\item \texttt{TothFormula}: for $n\ge1$, $a(n)=n^3\prod_{p\mid n,\,p\ne2}(1-1/p^2)$ in $\mathbb Q$ (Hypothesis~\ref{hyp:T}).\end{itemize}""",
 trust=STD + r" and the named hypothesis.",
 refs=oeis("A208895","Number of solutions of x^2+y^2+z^2+t^2 == 1 (mod n)") + "\n" + r"\bibitem{Toth} L.~T\'oth, \emph{Counting solutions of quadratic congruences in several variables revisited}, J. Integer Seq. \textbf{17} (2014), Article 14.11.6."))

PAPERS.append(dict(name="A248183", file="A248183", msc="11B83, 11A99",
 kw="telescoping sums, floor function, congruences modulo 8",
 title=r"A closed form for OEIS A248183: proof of Oudra's formula $a(n)=\lfloor\sqrt{n^2/2+1}-1/2\rfloor$",
 abstract=r"""Let $a(n)$ be the least $k\ge1$ with $\frac14-\sum_{h=1}^k\frac1{h(h+1)(h+2)}<\frac1{n^2}$ (OEIS A248183). R.~Oudra conjectured in 2023 that $a(n)=\lfloor\sqrt{n^2/2+1}-1/2\rfloor$ for $n>1$. We prove it by telescoping and a congruence modulo $8$. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $S(k)=\sum_{h=1}^k\frac1{h(h+1)(h+2)}$, so $S(k)\to\frac14$. OEIS A248183~\cite{A248183} is $a(n)=\min\{k\ge1:\frac14-S(k)<\frac1{n^2}\}$. The entry records the conjecture (R.~Oudra, 2023) that we prove here.
\begin{theorem}\label{thm:main} For $n\ge2$, $a(n)=\bigl\lfloor\sqrt{n^2/2+1}-1/2\bigr\rfloor$. \end{theorem}

\section{Proof}
From $\frac1{h(h+1)(h+2)}=\frac12\bigl(\frac1{h(h+1)}-\frac1{(h+1)(h+2)}\bigr)$ the sum telescopes:
\[ \frac14-S(k)=\frac1{2(k+1)(k+2)}. \]
So the condition at $k$ is $n^2<2(k+1)(k+2)$. Since $4\cdot 2(k+1)(k+2)=2\bigl((2k+3)^2-1\bigr)$, this is $2n^2+1<(2k+3)^2$. Hence $a(n)$ is the least $k\ge1$ with $(2k+3)^2>2n^2+1$.

On the other side, $K=\lfloor\sqrt{n^2/2+1}-1/2\rfloor$ is characterized by $K+\frac12\le\sqrt{n^2/2+1}<K+\frac32$, i.e.
\[ (2K+1)^2\le 2n^2+4<(2K+3)^2, \]
so $K$ is the least integer with $(2K+3)^2>2n^2+4$. The two descriptions can differ only if some odd square $(2k+3)^2$ lies in $\{2n^2+2,\,2n^2+3,\,2n^2+4\}$. The first and last are even. An odd square is $\equiv1\pmod8$, while $2n^2+3\equiv3$ or $5\pmod8$. So this never happens, and $a(n)=K$. (For $n\ge2$, $K\ge1$, so the constraint $k\ge1$ is harmless.) \qed
""",
 thms=r"\texttt{A248183.a\_eq}: for $n\ge2$, $a(n)=\lfloor\sqrt{n^2/2+1}-1/2\rfloor$ as integers",
 hyps="", trust=STD + ".",
 refs=oeis("A248183","Least k such that 1/4 - Sum_{h=1..k} 1/(h(h+1)(h+2)) < 1/n^2")))

PAPERS.append(dict(name="A248186", file="A248186", msc="11B83, 11A99",
 kw="telescoping sums, floor function, cubic inequalities",
 title=r"A closed form for OEIS A248186: proof of Oudra's formula $a(n)=\lfloor rn+r^2/n-1\rfloor$ with $r=3^{-1/3}$",
 abstract=r"""Let $a(n)$ be the least $k\ge1$ with $\frac1{18}-\sum_{h=1}^k\frac1{h(h+1)(h+2)(h+3)}<\frac1{n^3}$ (OEIS A248186). R.~Oudra conjectured in 2023 that $a(n)=\lfloor rn+r^2/n-1\rfloor$ with $r=3^{-1/3}$, for $n>2$. We prove it. The key is the exact identity $g(rn+r^2/n)=n^3/3+1/(9n^3)$ for $g(t)=t^3-t$. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $T(k)=\sum_{h=1}^k\frac1{h(h+1)(h+2)(h+3)}$, so $T(k)\to\frac1{18}$. OEIS A248186~\cite{A248186} is $a(n)=\min\{k\ge1:\frac1{18}-T(k)<\frac1{n^3}\}$, and the entry records the conjecture (R.~Oudra, 2023) proved here.
\begin{theorem}\label{thm:main} Let $r=3^{-1/3}$. For $n\ge3$, $a(n)=\bigl\lfloor rn+r^2/n-1\bigr\rfloor$. \end{theorem}

\section{Proof}
The sum telescopes: $\frac1{18}-T(k)=\frac1{3(k+1)(k+2)(k+3)}$. With $g(t)=t^3-t=(t-1)t(t+1)$, the condition at $k$ reads $n^3<3g(k+2)$.

Put $x=rn$, so $x^3=n^3/3$, and $t_0=x+\frac1{3x}=rn+\frac{r^2}{n}$ (note $\frac1{3x}=\frac{r^3}{rn}=\frac{r^2}{n}$). Expanding,
\[ g(t_0)=x^3+x+\frac1{3x}+\frac1{27x^3}-x-\frac1{3x}=x^3+\frac1{27x^3}=\frac{n^3}3+\frac1{9n^3}. \]
Let $K=a(n)$ and $m=K+2$. Since $3g(m)$ is an integer greater than $n^3$, $g(m)\ge\frac{n^3+1}3>g(t_0)$; as $g$ is increasing on $[1,\infty)$, $t_0<m$. By minimality of $K$, either $K=1$ (and then $t_0>2=m-1$ is checked directly for $n\ge3$), or $3g(m-1)\le n^3$, so $g(m-1)\le n^3/3<g(t_0)$ and $m-1<t_0$. In both cases $m-1\le t_0<m$, i.e.\ $K\le t_0-1<K+1$, which is the claim. \qed
\begin{remark} The argument does not use the irrationality of $r$. Above $t_0$ the gap is large: any integer $m$ with $3g(m)>n^3$ has $g(m)-g(t_0)\ge\frac13-\frac1{9n^3}$. Below $t_0$ the proof only uses $g(t_0)-n^3/3=\frac1{9n^3}>0$. \end{remark}
""",
 thms=r"\texttt{A248186.a\_eq}: for $n\ge3$, $a(n)=\lfloor rn+r^2/n-1\rfloor$ as integers",
 hyps="", trust=STD + ".",
 refs=oeis("A248186","Least k such that 1/18 - Sum_{h=1..k} 1/(h(h+1)(h+2)(h+3)) < 1/n^3")))

PAPERS.append(dict(name="A248231", file="A248231", msc="11M06, 11B83, 26D15",
 kw="tails of zeta(5), telescoping bounds, floor function",
 title=r"Tails of $\zeta(5)$: proof of Oudra's formula $a(n)=\lfloor\sqrt{n^2/2-1}+1/2\rfloor$ in OEIS A248231",
 abstract=r"""Let $a(n)$ be the least $k$ with $\zeta(5)-\sum_{h=1}^k h^{-5}<n^{-4}$ (OEIS A248231). R.~Oudra conjectured in 2023 that $a(n)=\lfloor\sqrt{n^2/2-1}+1/2\rfloor$ for $n>1$. We prove it with explicit two-sided telescoping bounds for the tail $\sum_{h>k}h^{-5}$ and a congruence modulo $8$, without any numerical computation. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $T(k)=\sum_{h>k}h^{-5}=\zeta(5)-\sum_{h\le k}h^{-5}$. OEIS A248231~\cite{A248231} is $a(n)=\min\{k\ge0: T(k)<n^{-4}\}$. The entry records the conjecture (R.~Oudra, 2023) proved here.
\begin{theorem}\label{thm:main} For $n\ge2$, $a(n)=\bigl\lfloor\sqrt{n^2/2-1}+1/2\bigr\rfloor$. \end{theorem}
Since $T(k)\approx\frac1{4(k+1/2)^4}$, the condition $T(k)<n^{-4}$ is roughly $(2k+1)^2>2n^2$, and the content of the theorem is that the error terms never decide the outcome.

\section{Proof}
\emph{Telescoping bounds.} For real $a$ let $G_a(x)=\frac1{4x^4}-\frac a{x^6}$. One checks the one-step inequalities
\begin{align*}
G_a(h-\tfrac12)-G_a(h+\tfrac12)&\ge h^{-5}\quad (a=\tfrac16,\ h\ge3;\ \text{and }a=0,\ h\ge1),\\
G_a(h-\tfrac12)-G_a(h+\tfrac12)&\le h^{-5}\quad (a=\tfrac14,\ h\ge2).
\end{align*}
After clearing denominators, each is a polynomial inequality in $h$; substituting $h=t+h_0$ with $h_0$ the stated lower limit, the resulting polynomial in $t$ has only nonnegative coefficients, which proves it for $t\ge0$. Summing over $h>k$ and using $G_a(x)\to0$ gives, with $u=k+\frac12$,
\[ G_{1/4}(u)\le T(k)\le G_{1/6}(u)\qquad(k\ge1\text{ resp. }k\ge2). \]

\emph{The congruence.} Put $\delta=u^2-n^2/2$, so $4\delta=(2k+1)^2-2n^2$ is an integer. Since an odd square is $\equiv1\pmod 8$ and $2n^2\equiv0$ or $2\pmod 8$, we get $4\delta\equiv\pm1\pmod 8$. In particular $4\delta\notin\{-2,-3,-4\}$. Hence either $4\delta\ge-1$ or $4\delta\le-5$.

\emph{Conclusion.} If $4\delta\ge-1$, then $T(k)\le G_{1/6}(u)<\frac1{(2u^2+1/2)^2}\le\frac1{n^4}$, using $2u^2+\frac12=n^2+2\delta+\frac12\ge n^2$. If $4\delta\le-5$, then $T(k)\ge G_{1/4}(u)\ge\frac1{(2u^2+5/2)^2}\ge\frac1{n^4}$, using $2u^2+\frac52\le n^2$. (The middle inequalities $G_{1/6}(u)<(2u^2+\frac12)^{-2}$ and $G_{1/4}(u)\ge(2u^2+\frac52)^{-2}$ are again polynomial inequalities with positive coefficients after a shift; the cases $k=0,1$ are done by hand.) Therefore $T(k)<n^{-4}$ if and only if $(2k+1)^2\ge 2n^2-1$, and $a(n)$ is the least such $k$. Finally, $K=\lfloor\sqrt{n^2/2-1}+\frac12\rfloor$ is the least integer with $K+\frac12>\sqrt{n^2/2-1}$, i.e.\ with $(2K+1)^2>2n^2-4$; by the same congruence ($(2K+1)^2\notin\{2n^2-3,2n^2-2\}$), this is the least $K$ with $(2K+1)^2\ge 2n^2-1$. So $a(n)=K$. \qed
""",
 thms=r"\texttt{A248231.a\_eq}: for $n\ge2$, $a(n)=\lfloor\sqrt{n^2/2-1}+1/2\rfloor$ as integers, where $\zeta(5)$ is defined as the series $\sum_{h\ge1}h^{-5}$",
 hyps="", trust=STD + r". No numerical evaluation is used.",
 refs=oeis("A248231","Least k such that zeta(5) - Sum_{h=1..k} 1/h^5 < 1/n^4")))
