import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from refs import *
STD = "Standard axioms only (\\texttt{propext}, \\texttt{Classical.choice}, \\texttt{Quot.sound})"
PAPERS = []

PAPERS.append(dict(name="A033955", file="A033955", msc="11A41, 11N05",
 kw="prime remainders, primes in short intervals",
 title=r"Remainders of $p_n$ modulo the smaller primes: a proof of a conjecture in OEIS A033955",
 abstract=r"""Let $a(n)=\sum_{k<n}(p_n \bmod p_k)$, where $p_k$ is the $k$-th prime (OEIS A033955). A conjecture recorded in the entry (A.~del Arte, 2026) states that $a(n)>p_n$ for all $n>6$. We prove it, using Schoenfeld's explicit prime-gap theorem for large $p_n$ and a verified computation for the rest. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
For $n\ge1$ let $p_n$ be the $n$-th prime and
\[ a(n)=\sum_{k=1}^{n-1}\bigl(p_n \bmod p_k\bigr), \]
the sequence A033955 of the OEIS~\cite{A033955,OEIS}. The entry records the following conjecture of A.~del Arte (2026).
\begin{conjecture} For all $n>6$, $a(n)>p_n$. \end{conjecture}
The first values are $a(1),\dots,a(7)=0,1,3,4,8,13,18$, so the bound fails for $n\le6$ (with $a(6)=p_6=13$) and holds at $n=7$. We prove the conjecture.
\begin{theorem}\label{thm:main} Assume Schoenfeld's prime-gap estimate (Hypothesis~\ref{hyp:S}). Then $a(n)>p_n$ for every $n>6$. \end{theorem}
Hypothesis~\ref{hyp:S} is a published theorem~\cite[Theorem~12]{S76}; it is kept as an explicit assumption only because its proof (an explicit zero-free region and zero computations for $\zeta$) is not formalized.
\begin{hypothesis}[Schoenfeld~\cite{S76}]\label{hyp:S} For every real $x\ge 2010760$ there is a prime $q$ with $x<q<x\,(1+1/16597)$. \end{hypothesis}

\section{Proof}
\begin{lemma}\label{lem:three} Let $p$ be a prime. If there are three primes $q$ with $p/2<q<2p/3$, then $\sum_{q<p}(p\bmod q)>p$, the sum over primes $q<p$. \end{lemma}
\begin{proof} If $p/2<q<p$ then $p=1\cdot q+(p-q)$ with $0\le p-q<q$, so $p\bmod q=p-q$. For $q<2p/3$ this exceeds $p/3$. Three such primes contribute more than $p$, and all other terms are nonnegative. \end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:main}] Write $p=p_n$; then $n>6$ means $p\ge17$.

\emph{Large $p$.} Let $p\ge 4021520$ and $x_0=p/2\ge 2010760$. Hypothesis~\ref{hyp:S} gives a prime $q_1\in(x_0,x_0(1+\varepsilon))$ with $\varepsilon=1/16597$; applied at $x_1=q_1$ and then at $x_2=q_2$ it gives primes $q_1<q_2<q_3<x_0(1+\varepsilon)^3$. Since $(1+\varepsilon)^3<4/3$, all three lie in $(p/2,2p/3)$, and Lemma~\ref{lem:three} applies.

\emph{Middle range.} For $61<p<4021520$ the existence of three primes in $(p/2,2p/3)$ is checked by a program. The program is a function in Lean whose output is proved to imply the statement (a sound checker), and its evaluation is carried out by \texttt{native\_decide}.

\emph{Small range.} For $17\le p\le 61$ the inequality $a(n)>p_n$ is checked directly by the Lean kernel (\texttt{decide}). \end{proof}

\begin{remark} Each prime $q\in(p/2,2p/3)$ alone contributes more than $p/3$, so the conjecture is a statement about short intervals rather than about the whole sum; by the prime number theorem the number of primes in $(p/2,2p/3)$ grows like $p/(6\log p)$, and $a(n)$ is in fact of order $p_n^2/\log p_n$. \end{remark}
""",
 thms=r"\texttt{A033955.a\_gt\_prime (hS : SchoenfeldGap) : 6 < n → prime n < a n}",
 hyps=r"""\begin{itemize}\item \texttt{SchoenfeldGap}: for every natural $x\ge2010760$ there is a prime $q$ with $x<q$ and $16597\,q<16598\,x$ (Hypothesis~\ref{hyp:S}).\end{itemize}""",
 trust=STD + r", one evaluation by \texttt{native\_decide} (the check \texttt{checkAll\_4021520}, about two minutes), and the named hypothesis.",
 refs=oeis("A033955", "a(n) = Sum_{k=1..n-1} (prime(n) mod prime(k))") + "\n" + S76))

PAPERS.append(dict(name="A062854", file="A062854", msc="11N25, 11N05",
 kw="multiplication table, new products, prime counting",
 title=r"New products in the multiplication table: a proof of Ordowski's bound in OEIS A062854",
 abstract=r"""Let $a(n)$ be the number of products $ab$ with $1\le a,b\le n$ that do not occur with $1\le a,b\le n-1$ (OEIS A062854). T.~Ordowski conjectured in 2017 that $a(n)>n/\log n$ for $n>2$. We prove this, using Dusart's lower bound for $\pi(x)$ and a verified computation. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $M(n)$ be the number of distinct products $ab$ with $1\le a,b\le n$ (OEIS A027424), and $a(n)=M(n)-M(n-1)$ the number of new products in the $n\times n$ multiplication table (OEIS A062854~\cite{A062854}). The entry records the conjecture (T.~Ordowski, 2017):
\begin{conjecture} $a(n)>n/\log n$ for $n>2$. \end{conjecture}
\begin{theorem}\label{thm:main} Assume Dusart's lower bound for $\pi(x)$ (Hypothesis~\ref{hyp:D}). Then $a(n)>n/\log n$ for all $n\ge 3$. \end{theorem}
\begin{hypothesis}[Dusart~{\cite[Theorem~6.9]{Dusart10}}]\label{hyp:D} For all $x\ge 599$, $\pi(x)\ge \dfrac{x}{\log x}\Bigl(1+\dfrac{1}{\log x}\Bigr)$. \end{hypothesis}

\section{Proof}
\begin{lemma}\label{lem:new} Let $n\ge 2$. Then $a(n)\ge \pi(n)-\pi(\lfloor\sqrt n\rfloor)$. \end{lemma}
\begin{proof} Let $p$ be a prime with $\sqrt n<p\le n$ and put $j=\lfloor n/p\rfloor\ge1$, so $jp\le n$ and the product $N_p=n\cdot jp$ occurs in the $n\times n$ table. Suppose $N_p=ab$ with $a,b\le n-1$. Since $p\mid ab$, we may assume $p\mid a$; write $a=pa'$. Then $a'\le (n-1)/p<n/p$, so $a'\le j$. Then $b=njp/(pa')=nj/a'\ge n$, a contradiction. So each $N_p$ is new. The numbers $jp$ are distinct for distinct $p$: $p$ is the largest prime factor of $jp$ because $j\le n/p<p$. Hence the $N_p$ are distinct, and $a(n)$ is at least the number of primes in $(\sqrt n,n]$. \end{proof}

\begin{proof}[Proof of Theorem~\ref{thm:main}] By Lemma~\ref{lem:new} it suffices to show $\pi(n)-\pi(\lfloor\sqrt n\rfloor)>n/\log n$.

\emph{Large $n$.} Let $n\ge 3\cdot10^6$. Hypothesis~\ref{hyp:D} gives $\pi(n)\ge n/\log n+n/\log^2 n$, and trivially $\pi(\lfloor\sqrt n\rfloor)\le\sqrt n$. From $\log n\le 12\,n^{1/12}$ one gets $\log^2 n\le 144\,n^{1/6}<\sqrt n$ for $n\ge 3\cdot 10^6$, so $\sqrt n<n/\log^2 n$, and the claim follows.

\emph{Middle range.} For $223\le n<3\cdot10^6$ the inequality $\pi(n)-\pi(\lfloor\sqrt n\rfloor)>n/\log n$ is checked by a verified loop (\texttt{native\_decide}); the real number $\log n$ is replaced by a rational lower bound $(j/32)\log 2$ with $2^j\le n^{32}$, which suffices.

\emph{Small range.} For $3\le n<223$ the new products are counted directly. \end{proof}
\begin{remark} The bound $a(n)\ge\pi(n)-\pi(\sqrt n)$ is far from the truth for composite $n$ but is of the right order for prime $n$, where $a(p)$ counts the $p$ products $p\cdot b$, $b\le p$. \end{remark}
""",
 thms=r"\texttt{A062854.a\_gt (hL : DusartPiLower)}: for $n\ge3$, $n/\log n<a(n)$",
 hyps=r"""\begin{itemize}\item \texttt{DusartPiLower}: for all natural $x\ge599$, $(x/\log x)(1+1/\log x)\le\pi(x)$ (Hypothesis~\ref{hyp:D}).\end{itemize}""",
 trust=STD + r", two evaluations by \texttt{native\_decide} (\texttt{small\_ok}, \texttt{mid\_ok}), and the named hypothesis.",
 refs=oeis("A062854", "Number of new products in the n X n multiplication table") + "\n" + D10))

PAPERS.append(dict(name="A074766", file="A074766", msc="11N05, 11A41",
 kw="n-th prime, explicit bounds",
 title=r"$p_{2n}-2p_n<2n$: a proof of Sand's conjecture in OEIS A074766",
 abstract=r"""OEIS A074766 is $a(n)=p_{2n}-2p_n-n$, where $p_k$ is the $k$-th prime. J.~Sand conjectured in 2002 that $p_{2n}-2p_n<2n$ for all $n\ge1$, i.e.\ $a(n)<n$. We prove this from Dusart's 1999 explicit bounds for $p_k$ and a verified table of primes. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $p_k$ denote the $k$-th prime. OEIS A074766~\cite{A074766} is $a(n)=p_{2n}-2p_n-n$, and the entry records the conjecture (J.~Sand, 2002):
\begin{conjecture} $p_{2n}-2p_n<2n$ for all $n\ge 1$. \end{conjecture}
\begin{theorem}\label{thm:main} Assume Dusart's bounds (Hypothesis~\ref{hyp:D}). Then $p_{2n}-2p_n<2n$ for all $n\ge1$. \end{theorem}
\begin{hypothesis}[Dusart~\cite{Dusart99}]\label{hyp:D} (i) $p_k\ge k(\log k+\log\log k-1)$ for $k\ge2$; (ii) $p_k\le k(\log k+\log\log k-0.9484)$ for $k\ge 39017$. \end{hypothesis}

\section{Proof}
\emph{Large $n$.} Let $n\ge19509$, so $2n\ge39017$. By Hypothesis~\ref{hyp:D},
\begin{align*} p_{2n}-2p_n&\le 2n\bigl(\log 2n+\log\log 2n-0.9484\bigr)-2n\bigl(\log n+\log\log n-1\bigr)\\ &= 2n\bigl(\log 2+(\log\log 2n-\log\log n)+0.0516\bigr). \end{align*}
Since $\log\log 2n-\log\log n=\log(1+\log 2/\log n)\le\log 2/\log n<0.072$ for $n\ge19509$, the bracket is less than $0.6932+0.072+0.0516<0.82<1$. Hence $p_{2n}-2p_n<2n$.

\emph{Small $n$.} For $1\le n<19509$ we have $2n<39018$ and $p_{2n}<480000$. A table of all primes below $480000$ is computed by a sieve in Lean that is proved to return exactly the primes in order (the function \texttt{primeArr} in \texttt{Primes.lean}), and the inequality is checked for each $n$ by \texttt{native\_decide}. \qed

\begin{remark} By the prime number theorem $p_{2n}-2p_n\sim 2n\log 2$, so the ratio $(p_{2n}-2p_n)/(2n)$ tends to $\log2\approx0.693$. The conjecture is therefore true with room to spare for large $n$, and the work lies in making the error terms explicit. \end{remark}
""",
 thms=r"\texttt{A074766.lt}: for $n\ge1$, $p_{2n}-2p_n<2n$, under the hypotheses below",
 hyps_plural=True,
 hyps=r"""\begin{itemize}\item \texttt{Dusart1999Lower}: $k(\log k+\log\log k-1)\le p_k$ for $k\ge2$; \item \texttt{Dusart1999Upper}: $p_k\le k(\log k+\log\log k-0.9484)$ for $k\ge39017$.\end{itemize}""",
 trust=STD + r", one evaluation by \texttt{native\_decide} (\texttt{check\_ok}), and the two named hypotheses.",
 refs=oeis("A074766", "a(n) = prime(2n) - 2 prime(n) - n") + "\n" + D99))

PAPERS.append(dict(name="A077510", file="A077510", msc="11N05, 11A41",
 kw="prime gaps, prime counting function",
 title=r"The next prime after $k$ is at most $k+\pi(k)$: a proof of Murthy's conjecture in OEIS A077510",
 abstract=r"""OEIS A077510 lists the $k$ for which $k+\pi(k)$ is prime. A.~Murthy conjectured in 2002 that for $k>5$ the least prime greater than $k$ is at most $k+\pi(k)$. We prove this from Dusart's prime-gap theorem, the Rosser--Schoenfeld lower bound for $\pi(x)$, and a verified table of primes. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
OEIS A077510~\cite{A077510} lists the numbers $k$ such that $k+\pi(k)$ is prime. The entry records the following conjecture (A.~Murthy, 2002).
\begin{conjecture} For $k>5$, if $p_n\le k<p_{n+1}$, then $p_{n+1}\le k+\pi(k)$. \end{conjecture}
In other words, the interval $(k,k+\pi(k)]$ always contains a prime when $k\ge6$. (It is also true for $2\le k\le5$, and false for $k=1$.)
\begin{theorem}\label{thm:main} Assume Hypotheses~\ref{hyp:D} and~\ref{hyp:RS}. Then for every $k\ge6$ there is a prime $q$ with $k<q\le k+\pi(k)$. \end{theorem}
\begin{hypothesis}[Dusart~{\cite[Proposition~6.8]{Dusart10}}]\label{hyp:D} For every $k\ge 3.8\cdot10^6$ there is a prime $q$ with $k<q\le k\bigl(1+1/(25\log^2k)\bigr)$. \end{hypothesis}
\begin{hypothesis}[Rosser--Schoenfeld~{\cite[Corollary~1, (3.5)]{RS62}}]\label{hyp:RS} $\pi(x)>x/\log x$ for $x\ge17$. \end{hypothesis}
(Dusart proves Hypothesis~\ref{hyp:D} for $x\ge396738$; we only use it from $3.8\cdot 10^6$ on.)

\section{Proof}
\emph{Large $k$.} Let $k\ge3.8\cdot10^6$. Hypothesis~\ref{hyp:D} gives a prime $q\in(k,k+k/(25\log^2k)]$. Since $25\log k>1$, we have $k/(25\log^2 k)<k/\log k<\pi(k)$ by Hypothesis~\ref{hyp:RS}.

\emph{Small $k$.} Let $6\le k<3.8\cdot10^6$ and $j=\pi(k)$. Index the primes from $0$, so $p_0=2$, and the least prime above $k$ is $p_j$, while $p_{j-1}\le k$. It is enough that $p_j\le p_{j-1}+j$ for every $j$ in the range, since then $p_j\le k+\pi(k)$. This inequality between consecutive primes is checked on a verified table of the primes below $3.81\cdot 10^6$ by \texttt{native\_decide}. \qed
\begin{remark} The statement is much weaker than what is true: by Hypothesis~\ref{hyp:D} the gap after $k$ is $O(k/\log^2k)$, a factor $\log k$ smaller than $\pi(k)$. The content of the conjecture is the uniformity down to $k=6$. \end{remark}
""",
 thms=r"\texttt{A077510.next\_prime\_le}: for $k\ge6$ there is a prime $q$ with $k<q\le k+\pi(k)$, under the hypotheses below",
 hyps_plural=True,
 hyps=r"""\begin{itemize}\item \texttt{DusartGap2010}: for $k\ge3800000$ there is a prime $q$ with $k<q\le k(1+1/(25\log^2 k))$; \item \texttt{RosserSchoenfeldPi}: $k/\log k<\pi(k)$ for $k\ge17$.\end{itemize}""",
 trust=STD + r", one evaluation by \texttt{native\_decide} (\texttt{check\_ok}), and the two named hypotheses.",
 refs=oeis("A077510", "Numbers k such that k + pi(k) is prime") + "\n" + D10 + "\n" + RS62))

PAPERS.append(dict(name="A127925", file="A127925", msc="11N05, 11A41",
 kw="midpoint convex primes, prime counting function",
 title=r"Midpoint convex primes and the prime counting function: a proof of Ordowski's characterization in OEIS A127925",
 abstract=r"""OEIS A127925 lists the primes $p_j$ with $2p_j<p_{j-i}+p_{j+i}$ for $1\le i\le j-1$ (McNew's midpoint convex primes). T.~Ordowski (2026) stated two characterizations in terms of $\pi$: (E) the terms are the $k>1$ with $2\pi(k)>\pi(k-m)+\pi(k+m)$ for all $0<m<k$, and the conjecture (C) that they are the $k>1$ for which $2\pi(k)=\pi(k-m)+\pi(k+m)$ has no solution $0<m<k$. We prove both, using Dusart's bounds for $\pi(x)$. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $p_1=2,p_2=3,\dots$ be the primes. OEIS A127925~\cite{A127925} lists the primes $p=p_j$ ($j\ge2$) such that
\[ 2p_j<p_{j-i}+p_{j+i}\qquad(i=1,\dots,j-1). \]
McNew~\cite{McNew} calls them midpoint convex primes. T.~Ordowski (2026) stated, for $k>1$:
\begin{itemize}
\item[(E)] $k$ is in A127925 if and only if $2\pi(k)>\pi(k-m)+\pi(k+m)$ for every $0<m<k$;
\item[(C)] (conjecture) $k$ is in A127925 if and only if $2\pi(k)=\pi(k-m)+\pi(k+m)$ has no solution with $0<m<k$.
\end{itemize}
\begin{theorem}\label{thm:main} Assume Hypothesis~\ref{hyp:D}. Then (E) and (C) hold for every $k>1$. \end{theorem}
\begin{hypothesis}[Dusart~{\cite[Theorem~6.9]{Dusart10}}]\label{hyp:D} For $x\ge599$, $\pi(x)\ge\frac{x}{\log x}(1+\frac1{\log x})$; for $x>1$, $\pi(x)\le\frac{x}{\log x}(1+\frac{1.2762}{\log x})$. \end{hypothesis}

\section{Proof}
Fix $k>1$ and put $f(m)=\pi(k+m)+\pi(k-m)-2\pi(k)$ for $0\le m<k$. Then $f(0)=0$ and
\[ f(m+1)-f(m)=[\,k+m+1\text{ prime}\,]-[\,k-m\text{ prime}\,]\in\{-1,0,1\}, \]
so $f$ moves in unit steps and cannot jump over $0$.

\begin{lemma}\label{lem:pi2x} $\pi(2x)<2\pi(x)$ for $x\ge 599$, and $\pi(2k-1)\le 2\pi(k)$ for all $k\ge2$, with strict inequality when $k\ge3$ is prime. \end{lemma}
\begin{proof} For $x\ge599$ this follows from Hypothesis~\ref{hyp:D} by comparing $\frac{2x}{\log 2x}(1+\frac{1.2762}{\log 2x})$ with $\frac{2x}{\log x}(1+\frac1{\log x})$. For $k\ge599$ the second claim follows from the first, since $\pi(2k-1)\le\pi(2k)$; for $k<599$ it is a finite check (\texttt{native\_decide}). \end{proof}
Lemma~\ref{lem:pi2x} gives $f(k-1)=\pi(2k-1)-2\pi(k)\le 0$, and $f(k-1)<0$ for prime $k\ge3$.

\emph{Composite $k$.} Then $k$ is not in A127925. Also $f(1)=[\,k+1\text{ prime}\,]-[\,k\text{ prime}\,]=[\,k+1\text{ prime}\,]\ge0$, so (E) fails; and since $f(1)\ge0\ge f(k-1)$ and $f$ moves in unit steps, $f$ has a zero in $[1,k-1]$, so the condition in (C) fails. Both sides of (E) and (C) are false.

\emph{Prime $k=p_j\ge3$.} Then $k+1$ is even, so $f(1)=-1$. Since $f$ moves in unit steps, $f$ has no zero on $[1,k-1]$ if and only if $f<0$ throughout. So the conditions of (C) and (E) coincide, and it remains to show that (E) characterizes A127925.

If $2p_j\ge p_{j-i}+p_{j+i}$ for some $i$, take $m=p_j-p_{j-i}$. Then $p_j+m\ge p_{j+i}$, so $\pi(k+m)\ge j+i$, and $\pi(k-m)=j-i$, hence $f(m)\ge0$. Conversely, if $f(m)\ge0$ for some $0<m<k$, let $i=j-\pi(k-m)$. The case $\pi(k-m)=0$ would mean $m=k-1$, excluded since $f(k-1)<0$. Since $k-m<k=p_j$ we have $\pi(k-m)\le j-1$, so $1\le i\le j-1$; moreover $p_{j-i}\le k-m$, and $\pi(k+m)\ge 2j-(j-i)=j+i$ gives $p_{j+i}\le k+m$. Adding, $p_{j-i}+p_{j+i}\le 2k=2p_j$.

\emph{$k=2$.} Here $m$ ranges over $\{1\}$, $f(1)=\pi(3)+\pi(1)-2\pi(2)=0$, and $2$ is not in A127925 (the data begin at $3$). \qed
""",
 thms_plural=True,
 thms=r"\texttt{A127925.ordowski\_E} and \texttt{A127925.ordowski\_C}, for every $k>1$",
 hyps_plural=True,
 hyps=r"""\begin{itemize}\item \texttt{DusartPiLower}: $(x/\log x)(1+1/\log x)\le\pi(x)$ for $x\ge599$; \item \texttt{DusartPiUpper}: $\pi(x)\le(x/\log x)(1+1.2762/\log x)$ for $x\ge2$.\end{itemize}""",
 trust=STD + r", one evaluation by \texttt{native\_decide} (\texttt{small\_ok}, the range $k<599$), and the two named hypotheses.",
 refs=oeis("A127925", "Primes prime(j) with 2 prime(j) < prime(j-i) + prime(j+i) for i = 1..j-1") + "\n" + D10 + "\n" + r"\bibitem{McNew} N.~McNew, \emph{Convex hull of the prime number graph}, in: Combinatorial and Additive Number Theory II, Springer Proc. Math. Stat. 220, Springer, 2018."))

PAPERS.append(dict(name="A269043", file="A269043", msc="11N05, 11A41",
 kw="sums of primes, pigeonhole principle",
 title=r"Repeated values of $p_{n+k}+p_{n-k}$: a proof of Lagneau's conjecture in OEIS A269043",
 abstract=r"""For $n\ge2$ let $a(n)$ be the number of distinct values occurring at least twice among $v_k(n)=p_{n+k}+p_{n-k}$, $1\le k\le n-1$ (OEIS A269043). M.~Lagneau conjectured in 2016 that $a(n)>0$ for $n>3$. We prove this from Dusart's 1999 bounds for $p_k$, a pigeonhole argument, and a verified table of primes. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
Let $p_k$ be the $k$-th prime and $v_k(n)=p_{n+k}+p_{n-k}$ for $1\le k\le n-1$. Let $a(n)$ be the number of distinct values that occur at least twice in the list $v_1(n),\dots,v_{n-1}(n)$; this is OEIS A269043~\cite{A269043} (M.~Lagneau, 2016). The entry records:
\begin{conjecture} $a(n)>0$ for $n>3$. \end{conjecture}
\begin{theorem}\label{thm:main} Assume Dusart's bounds (Hypothesis~\ref{hyp:D}). For every $n\ge4$ there are $1\le k<k'\le n-1$ with $v_k(n)=v_{k'}(n)$. Hence $a(n)>0$ for $n>3$. \end{theorem}
\begin{hypothesis}[Dusart~\cite{Dusart99}]\label{hyp:D} (i) $p_k\ge k(\log k+\log\log k-1)$ for $k\ge2$; (ii) $p_k\le k(\log k+\log\log k-0.9484)$ for $k\ge 39017$. \end{hypothesis}

\section{Proof}
\emph{Large $n$.} Let $n\ge78034$ and $K=\lfloor n/2\rfloor$. For $1\le k\le K$ both indices satisfy $n\pm k\ge n-K\ge39017$, so Hypothesis~\ref{hyp:D} applies to both. Put $s=\log n$ and $\ell=\log\log n$. Elementary inequalities for $\log$ (such as $\log(1+u)\le u$) then give for $1\le k\le K$
\[ 2n(s+\ell-1)-\frac{n}{s-1}\ \le\ v_k(n)\ \le\ 2n(s+\ell-0.9484)+\frac n2\Bigl(1+\frac1s\Bigr). \]
The length of this interval is $2n\cdot0.0516+\frac{n}{s-1}+\frac n2(1+\frac1s)<0.75\,n$ for $n\ge78034$. All $v_k(n)$ are even (sums of two odd primes, as $n-k\ge 2$), so the interval holds fewer than $0.375\,n+1<K$ even numbers, while there are $K$ values $v_1(n),\dots,v_K(n)$. By the pigeonhole principle two of them coincide.

\emph{Small $n$.} For $4\le n<78034$ a verified table of the primes below $10^6$ is searched, and in every case a repeat $v_k(n)=v_{k'}(n)$ with $k'\le80$ is found (\texttt{native\_decide}). \qed
\begin{remark} The argument gives many coincidences: at least $K-0.375n-1\gg n$ of the values $v_1(n),\dots,v_K(n)$ repeat an earlier one. The original project proof used Dusart's 2010 bounds and $K=3n/4$; the 1999 bounds with $K=n/2$ shorten the finite check. \end{remark}
""",
 thms=r"\texttt{A269043.exists\_repeat}: for $n\ge4$ there are $1\le k<k'\le n-1$ with $v_k(n)=v_{k'}(n)$, under the hypotheses below",
 hyps_plural=True,
 hyps=r"""\begin{itemize}\item \texttt{Dusart1999Lower}: $k(\log k+\log\log k-1)\le p_k$ for $k\ge2$; \item \texttt{Dusart1999Upper}: $p_k\le k(\log k+\log\log k-0.9484)$ for $k\ge39017$.\end{itemize}""",
 trust=STD + r", one evaluation by \texttt{native\_decide} (\texttt{check\_ok}), and the two named hypotheses.",
 refs=oeis("A269043", "Number of distinct values taken at least twice by prime(n+k) + prime(n-k)") + "\n" + D99))
