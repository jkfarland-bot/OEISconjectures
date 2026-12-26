import sys, os; sys.path.insert(0, os.path.dirname(__file__))
from refs import *
STD = "Standard axioms only (\\texttt{propext}, \\texttt{Classical.choice}, \\texttt{Quot.sound})."
NOHYP = ""
PAPERS = []

PAPERS.append(dict(name="A270361", file="A270361", msc="11A41, 11D09",
 kw="primes, sums of two squares",
 title=r"At most one odd prime $q<p$ with $pq-1$ a square: a proof of the conjecture in OEIS A270361",
 abstract=r"""OEIS A270361 lists the odd primes $p$ for which some odd prime $q<p$ makes $pq-1$ a perfect square. A conjecture recorded in the entry (R.~R.~Forberg, 2016) states that for each odd prime $p$ there is at most one such $q$. We give a short proof and a Lean~4 formalization.""",
 body=r"""
\section{Introduction}
OEIS A270361~\cite{A270361} lists the odd primes $p$ such that $pq-1$ is a square for some odd prime $q<p$. The entry (R.~R.~Forberg, 2016) records the following conjecture.
\begin{conjecture} For any odd prime $p$ there is at most one odd prime $q<p$ such that $pq-1$ is a square. \end{conjecture}
\begin{theorem}\label{thm:main} Let $p$ be an odd prime. If $q_1,q_2<p$ are odd primes and $pq_1-1$, $pq_2-1$ are squares, then $q_1=q_2$. \end{theorem}

\section{Proof}
Write $pq_i=x_i^2+1$ with $x_i\ge0$. Since $pq_i$ is odd, $x_i$ is even. Since $x_i^2<pq_i<p^2$, we have $0\le x_i<p$. Now
\[ p\mid (x_1^2+1)-(x_2^2+1)=(x_1-x_2)(x_1+x_2). \]
Suppose $x_1\ne x_2$. Then $0<|x_1-x_2|<p$, so $p\nmid x_1-x_2$, and $p\mid x_1+x_2$. But $x_1+x_2$ is even, positive, and less than $2p$; the only multiple of $p$ in $(0,2p)$ is $p$ itself, which is odd. This is a contradiction. Hence $x_1=x_2$ and $q_1=(x_1^2+1)/p=q_2$. \qed
\begin{remark} The proof uses only that $p$ is an odd prime and that $q_1,q_2<p$ are odd; primality of the $q_i$ plays no role. Primality of $p$ is used only to split the product $(x_1-x_2)(x_1+x_2)$. \end{remark}
""",
 thms=r"\texttt{A270361.unique\_q}", hyps="", trust=STD,
 refs=oeis("A270361", "Odd primes p such that p q - 1 is a square for some odd prime q < p")))

PAPERS.append(dict(name="A343974", file="A343974", msc="11P32, 11A41",
 kw="Goldbach representations, congruences",
 title=r"Disjoint Goldbach prime sets for $k$ and $k+2$: one inclusion of the conjectured description of OEIS A343974",
 abstract=r"""OEIS A343974 lists the even $k$ such that no prime occurs both in a representation of $k$ and in a representation of $k+2$ as a sum of two odd primes. The entry records the conjecture that every term is $\equiv2\pmod 6$ with $k-3$ not prime (an unsigned comment in the entry of G.~Kalogeropoulos, 2021), and H.~Pfoertner's conjectured formula $a(n)=6\,\mathrm{A046953}(n)+2$ says that the terms are exactly these numbers. We prove the inclusion not covered by the comment: every $k\equiv2\pmod6$, $k\ge8$, with $k-3$ not prime is a term. The proof is a mod-3 argument and is formalized in Lean~4. We also note that no $k\equiv 2\pmod 6$, $k\ge8$, with $k-3$ prime is a term. What remains open is exactly that no term is $\equiv 0$ or $4\pmod 6$.""",
 body=r"""
\section{Introduction}
For even $k$ let $G(k)$ be the set of primes $s$ such that $s$ and $k-s$ are both odd primes. OEIS A343974~\cite{A343974} (G.~Kalogeropoulos, 2021) lists the even $k$ with $G(k)\cap G(k+2)=\emptyset$; its data begin at $38$, so the degenerate values $k=0,2,4$, for which $G(k)=\emptyset$, are not counted. The entry records, as an unsigned comment, the conjecture that $a(n)\equiv2\pmod6$ with $a(n)-3$ not prime; H.~Pfoertner (2021) added the conjectured formula $a(n)=6\,b(n)+2$, where $b$ is A046953 (the $m$ with $6m-1$ composite). Together they say:
\begin{conjecture} A343974 is the set of $k\equiv 2\pmod 6$, $k\ge8$, such that $k-3$ is not prime. \end{conjecture}
We prove one inclusion, which is not the one the entry calls a conjecture in words: the entry's comment says that every term has the stated form, and that direction stays open.
\begin{theorem}\label{thm:main} If $k\equiv2\pmod6$ and $k-3$ is not prime, then $G(k)\cap G(k+2)=\emptyset$. Hence every such $k\ge8$ is in A343974. \end{theorem}
(The emptiness statement also holds for $k=2$, both sets being empty; the Lean theorem is stated for all $k$ in this literal sense.) For $k=8,14,\dots,32$ the number $k-3$ is prime, so the first instance is $k=38$, the first term of the sequence. The converse inclusion, that every term is $\equiv2\pmod 6$ with $k-3$ composite, is not proved here. Its open part (see the remark below) is that $G(k)\cap G(k+2)\neq\emptyset$ for every even $k\ge6$ with $k\equiv0$ or $4\pmod6$, a statement of Goldbach type.

\section{Proof}
Suppose $s\in G(k)\cap G(k+2)$. Then $s$, $k-s$ and $k+2-s$ are all prime. Modulo $3$, with $k\equiv2$, these three numbers are $s$, $2-s$ and $1-s$. One of them is $\equiv0\pmod 3$: $s$ itself if $s\equiv0$, $1-s$ if $s\equiv1$, and $2-s$ if $s\equiv2$. A prime divisible by $3$ equals $3$.
\begin{itemize}
\item If $s=3$ or $k-s=3$, then $k-3$ is prime ($k-3=k-s$ or $k-3=s$), contrary to assumption.
\item If $k+2-s=3$, then $k-s=1$, which is not prime.
\end{itemize}
So no such $s$ exists. \qed
\begin{remark} The argument shows that for $k\equiv2\pmod6$ the only possible common prime is $s=3$ or $s=k-3$. Conversely, if $k\equiv 2\pmod 6$, $k\ge8$, and $k-3$ is prime, then $s=k-3$ is a common prime, since $k-s=3$ and $(k+2)-s=5$ are prime; so $k$ is not a term. (This easy direction is not formalized.) Hence, for $k\equiv2\pmod6$ and $k\ge8$, $k$ is a term if and only if $k-3$ is not prime. The remaining part of the conjecture is that no even $k\ge6$ with $k\equiv 0$ or $4\pmod 6$ is a term. There the mod-3 obstruction disappears. \end{remark}
""",
 thms=r"\texttt{A343974.mem\_of\_mod\_six}", hyps="", trust=STD,
 refs=oeis("A343974", "Numbers k such that the sets of primes in the Goldbach partitions of k and k+2 are disjoint") + "\n" + oeis("A046953", "Numbers m such that 6m-1 is composite")))

PAPERS.append(dict(name="A379288", file="A379288", msc="11A25, 05A17",
 kw="divisors, 2-dense sublists, symmetric representation of sigma",
 title=r"Heads of 2-dense sublists of divisors: Pol's conjectures in OEIS A379288 and A239657, and consequences for A237271, A239663, A243982",
 abstract=r"""Call a divisor $p$ of $n$ a head if it exceeds twice every smaller divisor of $n$. The heads are the smallest elements of the 2-dense sublists of divisors of $n$. We show that the heads of $n$ are exactly the odd divisors $e$ of $n$ such that no divisor $j$ of $n$ satisfies $j<e<2j$, i.e.\ row $n$ of OEIS A379288. This proves Conjectures 2, 3 and 4 of A379288 (O.~E.~Pol) and, with Sylvester's classical count of partitions into consecutive parts, the conjecture in A239657. Combined with H.~Hoft's theorem that the rows of A379288 have length A237271$(n)$, it also gives the conjecture in A243982, Conjectures 2 and 3 of A237271, and Conjectures 3 and 4 of A239663. The unconditional parts are formalized in Lean~4; Hoft's theorem is not.""",
 body=r"""
\section{Introduction}
Let $1=d_1<d_2<\dots<d_\tau=n$ be the divisors of $n$. A \emph{2-dense sublist} is a maximal run $d_i,\dots,d_j$ of consecutive divisors with $d_{l+1}\le 2d_l$ for $i\le l<j$. Call a divisor $p$ a \emph{head} if $p>2d$ for every divisor $d<p$ of $n$, equivalently if $p=1$ or $p>2d'$ for the divisor $d'$ immediately before $p$. The heads are exactly the first elements of the 2-dense sublists.

OEIS A379288~\cite{A379288} (O.~E.~Pol) is the triangle whose row $n$ lists the odd divisors $e$ of $n$ such that no divisor $j$ of $n$ satisfies $j<e<2j$. The entry lists four conjectures. Conjecture~1, that the length of row $n$ equals A237271$(n)$ (the number of parts of the symmetric representation of $\sigma(n)$), has been proved by H.~Hoft. Conjectures 2 and 3 say that row $n$ consists of the smallest elements of the 2-dense sublists (Conjecture~2), equivalently of the divisors greater than twice the previous divisor (Conjecture~3). Conjecture~4 says that A005279 (the numbers $n$ having divisors $d<e<2d$) is the set of $n$ whose number A001227$(n)$ of odd divisors exceeds the number of 2-dense sublists.

\begin{theorem}[Key lemma]\label{thm:main} The heads of $n$ are exactly the entries of row $n$ of A379288. \end{theorem}

\section{Proof}
\emph{Heads are odd.} Let $p>1$ be an even divisor of $n$. Then $p/2$ divides $n$ and $2\cdot(p/2)=p$, so $p$ is not greater than twice the smaller divisor $p/2$. Hence every head is odd ($p=1$ is odd too).

\emph{Odd divisors.} Let $p$ be an odd divisor. It fails to be a head if and only if some divisor $d<p$ has $2d\ge p$. Since $p$ is odd, $2d=p$ is impossible, so this happens if and only if some divisor $d$ satisfies $d<p<2d$. This is precisely the condition excluded in row $n$ of A379288. \qed

\section{Consequences}
Let $h(n)$ be the number of heads. Since each 2-dense sublist has exactly one head, its first element, $h(n)$ is also the number of 2-dense sublists of the divisors of $n$. Let $\mathrm{od}(n)=$ A001227$(n)$ be the number of odd divisors. By Sylvester's classical theorem, $\mathrm{od}(n)$ is also the number of partitions of $n$ into consecutive positive parts (as recorded in A001227).
\begin{corollary}\label{cor} The following conjectures, as recorded in the OEIS, hold.
\begin{enumerate}
\item A379288, Conjectures 2 and 3: row $n$ is the set of heads.
\item A379288, Conjecture 4: $n$ is in A005279 if and only if $\mathrm{od}(n)>h(n)$.
\item A239657: A239657$(n)$ equals the number of partitions of $n$ into consecutive parts minus the number of 2-dense sublists, i.e.\ $\mathrm{od}(n)-h(n)$.
\end{enumerate}
\end{corollary}
\begin{proof} Item 1 is Theorem~\ref{thm:main}. For item 2, by Theorem~\ref{thm:main}, $\mathrm{od}(n)-h(n)$ counts the odd divisors $e$ having a divisor $j$ with $j<e<2j$. It remains to see that if $n$ has divisors $d<e<2d$ at all, then it has such a pair with $e$ odd. Argue by induction on $e$. If $e$ is odd we are done. If $e$ and $d$ are both even, then $d/2<e/2<d$ is a smaller pair of divisors. If $e$ is even and $d$ is odd, then $e/2<d<e=2\cdot(e/2)$, so $(e/2,d)$ is a pair with odd upper member. For item 3, A239657$(n)$ is by definition the number of odd divisors $m$ of $n$ having a divisor $d$ with $d<m<2d$, which is $\mathrm{od}(n)-h(n)$ by the same count, and $\mathrm{od}(n)$ is the number of partitions into consecutive parts. \end{proof}

\begin{remark}[Consequences of Hoft's theorem] H.~Hoft proved A379288 Conjecture~1: the length of row $n$ is A237271$(n)$, the number of parts of the symmetric representation of $\sigma(n)$. With Theorem~\ref{thm:main} this gives A237271$(n)=h(n)$, from which the following conjectures follow at once.
\begin{itemize}
\item A237271, Conjectures 2 and 3: A237271$(n)$ is the number of 2-dense sublists, and the number of divisors greater than twice the previous divisor.
\item A243982: A243982$(n)=\tau(n)-$A237271$(n)=\tau(n)-h(n)$ is the number of divisors $r$ with $r\le 2\cdot$(previous divisor), since these are exactly the divisors that are not heads.
\item A239663, Conjectures 3 and 4: A239663$(n)$, the least $k$ with A237271$(k)=n$, is the least $k$ with $n$ 2-dense sublists, equivalently with $n$ heads.
\end{itemize}
These depend on Hoft's theorem, which is not formalized here. The Lean theorem \texttt{a243982} proves only the identity $\tau(n)-h(n)=\#\{\text{non-heads}\}$. For A237271 Conjecture~2, the entry also links a Lean file from AlphaProof Nexus~\cite{APN}; it defines A237271$(n)$ by a divisor formula rather than by the symmetric representation of $\sigma(n)$, and proves that this formula counts the 2-dense sublists, using the same parity observation as Theorem~\ref{thm:main}. It does not replace Hoft's theorem. \end{remark}
""",
 thms_plural=True,
 thms=r"\texttt{heads\_eq\_row} (Theorem~\ref{thm:main}), \texttt{conj4}, \texttt{a239657} (in the form with $\mathrm{od}(n)$; Sylvester's theorem is not formalized), and the identity \texttt{a243982}, all in namespace \texttt{A379288}. The Lean code does not define 2-dense sublists; it works with heads directly",
 hyps="", trust=STD,
 refs="\n".join([oeis("A379288","Triangle read by rows: odd divisors e of n such that no divisor j of n satisfies j < e < 2j"),
   oeis("A237271","Number of parts in the symmetric representation of sigma(n)"),
   oeis("A239657"),
   oeis("A243982"),
   oeis("A239663"),
   oeis("A005279","Numbers having divisors d, e with d < e < 2d"),
   oeis("A001227","Number of odd divisors of n"),
   r"\bibitem{APN} Google DeepMind, \emph{AlphaProof Nexus: A237271 Lean file}, 2026, \url{https://github.com/google-deepmind/alphaproof-nexus-results/blob/main/APNOutputs/OEIS/oeis_a237271_conjecture_2.lean} (linked from A237271)."]),
 ai_extra=r" The consequences of Hoft's theorem listed at the end of Section~3, and item~3 of Corollary~\ref{cor}, which uses Sylvester's theorem, are checked only up to those theorems, which are not formalized."))

PAPERS.append(dict(name="A394399", file="A394399", msc="11A25, 11A41",
 kw="sum of divisors, twin primes",
 title=r"Twin-prime averages $k$ with $\gcd(k,\sigma(k))=3$ are twice squares: a proof of the conjecture in OEIS A394399",
 abstract=r"""OEIS A394399 lists the averages $k$ of twin prime pairs with $\gcd(k,\sigma(k))=3$. A conjecture recorded in the entry (A.~Sulaiman, 2026) states that every term has the form $2m^2$. We prove it, using the classical fact that $\sigma(n)$ is odd only when $n$ is a square or twice a square. The proof is formalized in Lean~4.""",
 body=r"""
\section{Introduction}
OEIS A394399~\cite{A394399} lists the numbers $k$ such that $k-1$ and $k+1$ are both prime (OEIS A014574) and $\gcd(k,\sigma(k))=3$, where $\sigma$ is the sum of divisors. The entry (A.~Sulaiman, 2026) records the conjecture:
\begin{conjecture} All terms are of the form $2m^2$. \end{conjecture}
\begin{theorem}\label{thm:main} If $k-1$ and $k+1$ are prime and $\gcd(k,\sigma(k))=3$, then $k=2m^2$ for some integer $m$. \end{theorem}

\section{Proof}
\begin{lemma}[classical]\label{lem:odd} If $\sigma(n)$ is odd, then $n=m^2$ or $n=2m^2$. \end{lemma}
\begin{proof} Write $n=2^a u$ with $u$ odd. Since $\sigma$ is multiplicative, $\sigma(n)=\sigma(2^a)\sigma(u)$, so $\sigma(u)$ is odd. For an odd prime power, $\sigma(p^e)=1+p+\dots+p^e\equiv e+1\pmod 2$, so every exponent in $u$ is even and $u$ is a square, $u=v^2$. If $a$ is even, $n=(2^{a/2}v)^2$; if $a$ is odd, $n=2(2^{(a-1)/2}v)^2$. \end{proof}
\begin{proof}[Proof of Theorem~\ref{thm:main}] The number $k$ is even, since otherwise $k-1$ and $k+1$ would be two even primes. As $\gcd(k,\sigma(k))=3$ is odd and $k$ is even, $\sigma(k)$ is odd. By Lemma~\ref{lem:odd}, $k=m^2$ or $k=2m^2$. If $k=m^2$, then $k-1=(m-1)(m+1)$ is prime only for $m=2$, i.e.\ $k=4$; but $\gcd(4,\sigma(4))=\gcd(4,7)=1\ne3$. Hence $k=2m^2$. \end{proof}
""",
 thms=r"\texttt{A394399.twice\_square} (with the lemma \texttt{odd\_sigma})", hyps="", trust=STD,
 refs=oeis("A394399", "Twin prime averages k with gcd(k, sigma(k)) = 3") + "\n" + oeis("A014574", "Average of twin prime pairs")))

PAPERS.append(dict(name="A274010", file="A274010", msc="11A05, 11A25",
 kw="Stechkin function, divisor function, floor function",
 title=r"The Stechkin function equals $\tau(n)+\tau(n-1)-2$: a proof of the conjecture in OEIS A274010",
 abstract=r"""OEIS A274010 counts the $m$ with $2\le m\le n$ for which $\lfloor n(m-1)/m\rfloor$ is divisible by $m-1$. R.~Oudra conjectured in 2020 that this equals $\tau(n)+\tau(n-1)-2$. R.~Israel added a proof to the entry on 20 December 2026. We give an independent short proof, found on 18 December 2026, and a Lean~4 formalization.""",
 body=r"""
\section{Introduction}
OEIS A274010~\cite{A274010} (the Boris Stechkin function) is
\[ a(n)=\#\Bigl\{m:\ 2\le m\le n,\ (m-1)\ \Big|\ \Bigl\lfloor\frac{n(m-1)}{m}\Bigr\rfloor\Bigr\}. \]
The entry records the conjecture (R.~Oudra, 2020) that $a(n)=\tau(n)+\tau(n-1)-2$ for $n\ge2$, where $\tau$ is the number of divisors. R.~Israel has since added a proof to the entry (20 December 2026). The proof below was found independently, two days earlier, and we record it together with a formal verification.
\begin{theorem}\label{thm:main} For $n\ge2$, $a(n)=\tau(n)+\tau(n-1)-2$. \end{theorem}

\section{Proof}
Fix $2\le m\le n$ and write $n=qm+r$ with $0\le r<m$. Then
\[ \frac{n(m-1)}{m}=q(m-1)+r-\frac rm, \]
so $\lfloor n(m-1)/m\rfloor=q(m-1)$ if $r=0$, and $=q(m-1)+(r-1)$ if $r\ge1$. In the second case $0\le r-1<m-1$, so the floor is divisible by $m-1$ exactly when $r=1$. Hence $m$ is counted if and only if $r\in\{0,1\}$, that is, $m\mid n$ or $m\mid n-1$. For $m\ge2$ these cannot both hold. Counting the divisors $m\ge2$ of $n$ and of $n-1$ (all of which are $\le n$) gives $(\tau(n)-1)+(\tau(n-1)-1)$. For $n=2$, $\tau(1)=1$ and the formula gives $a(2)=1$, which is correct. \qed
""",
 thms=r"\texttt{A274010.a\_eq}: for $n\ge2$, $a(n)+2=\tau(n)+\tau(n-1)$", hyps="", trust=STD,
 refs=oeis("A274010", "Number of m with 2 <= m <= n such that floor(n(m-1)/m) is divisible by m-1 (Boris Stechkin function)")))

PAPERS.append(dict(name="A288966", file="A288966", msc="11A51, 11Y05, 68W40",
 kw="factorization algorithm, least prime factor, loop invariant",
 title=r"The iteration count of the HyperbolaTiles algorithm: a proof of the formula conjectured in OEIS A288966",
 abstract=r"""OEIS A288966 is the number of iterations that the ``HyperbolaTiles'' algorithm, given in the entry as a Java program, needs to factor $n$. R.~Oudra conjectured in 2024 that $a(n)=n+\mathrm{lpf}(n)-n/\mathrm{lpf}(n)-1$ for $n>1$, where $\mathrm{lpf}$ is the least prime factor. We prove the formula by a loop invariant. The Java loop is transcribed line by line into Lean~4 and the formula is proved for that transcription.""",
 body=r"""
\section{Introduction}
OEIS A288966~\cite{A288966} is the number of iterations of the loop in the ``HyperbolaTiles'' program of the entry, which factors $n$ by walking along the hyperbola $xy=n$. The entry records the conjecture (R.~Oudra, 2024)
\begin{conjecture} $a(n)=n+A020639(n)-A032742(n)-1$ for $n>1$, \end{conjecture}
where A020639$(n)=\lpf(n)$ is the least prime factor of $n$ and A032742$(n)=n/\lpf(n)$ is its largest proper divisor.

The program keeps integers $i,x,y,p,q$, starts from $i=x=y=p=0$, $q=n$, and in each iteration updates them by fixed rules until a stopping condition holds; $i$ counts the iterations. We transcribe the loop line by line as a function \texttt{loop} with an explicit fuel bound, and let $\mathrm{tiles}(n)$ be its iteration count from the start state (or ``none'' if the fuel runs out).
\begin{theorem}\label{thm:main} For $n\ge2$, the loop terminates and $\mathrm{tiles}(n)=n+\lpf(n)-n/\lpf(n)-1$. \end{theorem}

\section{Proof}
\emph{Invariant.} After the first iteration the state is $p=1$, $q=n-1$. From then on the program maintains
\[ x=n-pq-p,\qquad y=n-(p+1)q. \]
So each iteration does one of three things, according to the sign of $y$: if $(p+1)q>n$ it lowers $q$ by one; if $(p+1)q<n$ it raises $p$ by one; and if $(p+1)q=n$ it stops.

\emph{The walk stays above the hyperbola.} The walk preserves $(p+1)(q+1)>n$. Moreover $p$ is raised from $p$ to $p+1$ only when $(p+1)q<n<(p+1)(q+1)$, and then $p+1\nmid n$, because $n/(p+1)$ would lie strictly between $q$ and $q+1$. By induction, when the walk reaches a state with first coordinate $p$, no $d\in[2,p]$ divides $n$.

\emph{Stopping point.} The walk stops at the first state with $(p+1)q=n$. By the previous paragraph, $p+1$ is then the least divisor of $n$ greater than $1$, i.e.\ $p+1=\lpf(n)$ and $q=n/\lpf(n)$. Conversely, the walk cannot pass $p+1=\lpf(n)$ without stopping: when $p+1=\lpf(n)$ is reached we have $(p+1)(q+1)>n$, so $q\ge n/\lpf(n)$; then $q$ decreases until $(p+1)q\le n$, and the first such $q$ is $n/\lpf(n)$, where the walk stops.

\emph{Counting.} The iterations are: the first one; $\lpf(n)-2$ iterations that raise $p$ from $1$ to $\lpf(n)-1$; $n-1-n/\lpf(n)$ iterations that lower $q$ from $n-1$ to $n/\lpf(n)$; and the final, stopping iteration. In total
\[ 1+(\lpf(n)-2)+\bigl(n-1-n/\lpf(n)\bigr)+1=n+\lpf(n)-n/\lpf(n)-1. \] \qed
""",
 thms=r"\texttt{A288966.tiles\_eq}: for $n\ge2$, \texttt{tiles n = some (n + n.minFac - n / n.minFac - 1)}. A data check against the first terms of the entry is also included (by \texttt{decide +kernel})",
 hyps="", trust=STD,
 refs=oeis("A288966", "Number of iterations of the HyperbolaTiles algorithm to factorize n") + "\n" + oeis("A020639","Least prime dividing n") + "\n" + oeis("A032742","Largest proper divisor of n")))

PAPERS.append(dict(name="A257007", file="A257007", msc="11E16, 11A25",
 kw="Zagier-reduced binary quadratic forms, divisor function, integer matrices",
 title=r"Zagier-reduced forms of discriminant $n^2\mp4$: proofs of Oudra's conjectures in OEIS A257007 and A257008",
 abstract=r"""Let $a(n)$ be the number of Zagier-reduced binary quadratic forms of discriminant $n^2-4$ (OEIS A257007), resp.\ $n^2+4$ (OEIS A257008). R.~Oudra conjectured in December 2026 that $a(n)=\frac12\sum_{k=1}^{n-1}\tau(k(n-k)-1)$, resp.\ $a(n)=\frac12\sum_{k=0}^{n}\tau(k(n-k)+1)$. We prove both by an explicit bijection between reduced forms and integer matrices of trace $n$ and determinant $\pm1$, followed by an involution. The proofs are formalized in Lean~4.""",
 body=r"""
\section{Introduction}
A binary quadratic form $Ax^2+Bxy+Cy^2$ with discriminant $D=B^2-4AC$ is \emph{Zagier-reduced}~\cite{Zagier} if $A>0$, $C>0$ and $B>A+C$. Let $F(D)$ be the number of Zagier-reduced forms of discriminant $D$. The entries A257007~\cite{A257007} and A257008~\cite{A257008} are $F(n^2-4)$ and $F(n^2+4)$, and record the conjectures (R.~Oudra, 1 and 3 December 2026)
\[ F(n^2-4)=\frac12\sum_{k=1}^{n-1}\tau\bigl(k(n-k)-1\bigr),\qquad F(n^2+4)=\frac12\sum_{k=0}^{n}\tau\bigl(k(n-k)+1\bigr). \]
\begin{theorem}\label{thm:main} For $n\ge1$ and $s=\pm1$,
\[ 2F(n^2-4s)=\sum_{\substack{0\le k\le n\\ k(n-k)-s\ge1}}\tau\bigl(k(n-k)-s\bigr). \]
For $s=1$ the sum runs over $1\le k\le n-1$ and for $s=-1$ over $0\le k\le n$, which gives both conjectures, with the convention $\tau(0)=0$ for the term $k=1$ at $n=2$ (the convention of Lean's \texttt{Nat.divisors}). \end{theorem}

\section{Proof}
Fix $s\in\{1,-1\}$ and $D=n^2-4s$. Let $\mathcal M$ be the set of integer matrices $\begin{pmatrix}a&b\\c&d\end{pmatrix}$ with
\[ a,d\ge0,\quad b,c\ge1,\quad a+d=n,\quad ad-bc=s. \]
\emph{Counting $\mathcal M$.} For each $a\in[0,n]$ we have $d=n-a$, and the pairs $(b,c)$ are the factorizations $bc=a(n-a)-s$ into positive factors. There are $\tau(a(n-a)-s)$ of them when $a(n-a)-s\ge1$ and none otherwise. So $|\mathcal M|$ is the sum in the theorem.

\emph{Bijection.} Let $\mathcal M^+=\{M\in\mathcal M: c+d>a+b\}$. The maps
\begin{gather*} (A,B,C)\mapsto(a,b,c,d)=\Bigl(\frac{n+2A-B}{2},\ B-A-C,\ A,\ \frac{n+B-2A}{2}\Bigr),\\ (a,b,c,d)\mapsto(A,B,C)=(c,\ d+2c-a,\ c+d-a-b) \end{gather*}
are mutually inverse bijections between Zagier-reduced forms of discriminant $D$ and $\mathcal M^+$. (One checks: $B\equiv n\pmod2$ because $B^2\equiv D\equiv n^2\pmod 4$; $a+d=n$; $ad-bc=(n^2-(B-2A)^2)/4-A(B-A-C)=(n^2-B^2+4AC)/4=s$; $b\ge1\iff B>A+C$; $c\ge1\iff A>0$; $c+d-a-b=C>0$; and $a,d\ge0$ follows from these.)

\emph{Involution.} The map $(a,b,c,d)\mapsto(d,c,b,a)$ preserves $\mathcal M$ (trace and determinant are unchanged) and exchanges the conditions $c+d>a+b$ and $c+d<a+b$. Equality $c+d=a+b$ is impossible: with $d=a+b-c$, the determinant condition becomes $a(a+b-c)-bc=(a-c)(a+b)=s=\pm1$, which forces $a+b=1$ since $a+b\ge b\ge1$. Then $a=0$, $b=1$, and $-c=s$, so $s=-1$ and $c=1$ (as $c\ge1$). But then $d=a+b-c=0$ and $n=a+d=0$, excluded by $n\ge1$. Hence $\mathcal M$ splits into $\mathcal M^+$ and its mirror image, $|\mathcal M|=2|\mathcal M^+|=2F(D)$. \qed

\begin{remark} In the formalization, forms are taken with natural-number coefficients, which loses nothing since $A,C>0$ and $B>A+C$ force $B>0$; the set of forms is written as a filter of a finite box, and a lemma shows that the box contains every reduced form. \end{remark}
""",
 thms_plural=True,
 thms=r"\texttt{A257007.a257007} and \texttt{A257007.a257008}, stating $2\cdot\#\mathrm{forms}(n^2\mp4)$ equals the respective divisor sum for $n\ge1$",
 hyps="", trust=STD,
 refs=oeis("A257007","Number of Zagier-reduced binary quadratic forms of discriminant n^2-4") + "\n" + oeis("A257008","Number of Zagier-reduced binary quadratic forms of discriminant n^2+4") + "\n" + r"\bibitem{Zagier} D.~Zagier, \emph{Zetafunktionen und quadratische K\"orper}, Springer, Berlin, 1981."))
