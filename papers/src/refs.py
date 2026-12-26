D99 = r"\bibitem{Dusart99} P.~Dusart, \emph{The $k$th prime is greater than $k(\ln k+\ln\ln k-1)$ for $k\ge 2$}, Math. Comp. \textbf{68} (1999), 411--415."
D10 = r"\bibitem{Dusart10} P.~Dusart, \emph{Estimates of some functions over primes without R.H.}, preprint, arXiv:1002.0442 (2010)."
RS62 = r"\bibitem{RS62} J.~B.~Rosser and L.~Schoenfeld, \emph{Approximate formulas for some functions of prime numbers}, Illinois J. Math. \textbf{6} (1962), 64--94."
S76 = r"\bibitem{S76} L.~Schoenfeld, \emph{Sharper bounds for the Chebyshev functions $\theta(x)$ and $\psi(x)$. II}, Math. Comp. \textbf{30} (1976), 337--360."
def oeis(a, title):
    title = title.replace("{", r"\{").replace("}", r"\}").replace("_", r"\_").replace("^", r"\textasciicircum{}")
    return r"\bibitem{" + a + r"} OEIS Foundation Inc., Entry " + a + r", \emph{" + title + r"}, \url{https://oeis.org/" + a + r"}."
