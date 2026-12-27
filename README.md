# Is the difference of these two polynomial quotients of Gaussian binomials coefficientwise nonnegative?

## Original statement

Let $q$ be an indeterminate. For integers $r\ge1$ set $[r]_q=1+q+\cdots+q^{r-1}$. For $a\ge0$ put $[a]!_q=\prod_{r=1}^a[r]_q$, with $[0]!_q=1$. For integers $0\le b\le a$, define the Gaussian binomial polynomial
$$C(a,b)=\frac{[a]!_q}{[b]!_q[a-b]!_q}.$$
For polynomials in $q$, write $U\succeq V$ if every coefficient of $U-V$ is nonnegative.
Choose four pairs of nonnegative integers with each lower index at most its upper index and put
$$F=C(A,B),\quad G=C(a,b),\quad H=C(D,E),\quad I=C(d,e).$$
Suppose that
$$F\succeq G,\qquad H\succeq I,\qquad \deg(FH)=\deg(GI).$$
Assume also that $F/I$ and $G/H$ are both polynomials in $q$. Is it always true that
$$\frac{FH-GI}{HI}=\frac{F}{I}-\frac{G}{H}\succeq 0\,?$$

## Source or original work

T. Amdeberhan posed the question on MathOverflow and specified both polynomial quotients in revision two. Wolfgang reported numerical tests in comment 1109460. Tewodros Amdeberhan and David Callan recall the binary word formula for Gaussian polynomials.

## Definitions and assumptions

The degree equality concerns the two products. Both quotients must be polynomials separately, as in the second version of the question.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

A coefficientwise comparison of two polynomial quotients of Gaussian binomials

https://api.stackexchange.com/2.3/revisions/36E359D7-B8E0-497C-AF2A-9BF5E174111F?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b310687afc00417684b792f / 6 / root

SHA-256: 003cd6ef4796eee0537e2fa60dc282edb6225554f6695cc25637f34c2dcd618a

MathOverflow question 430710, revision two, from the opening definitions through the final displayed inequality.

Recall $[n]_q=\frac{1-q^n}{1-q}, [n]!_q=[1]_q[2]_q\cdots[n]_q$ and the Gaussian polynomial $\binom{a}{b}_q=\frac{[a]!_q}{[b]!_q[a-b]!_q}$ with $[0]!_q:=1$.
Given two polynomials $U(q)=\sum_k\alpha_kq^k$ and $V(q)=\sum_k\beta_kq^k$, we write $U(q)\geq V(q)$ provided that $\alpha_k\geq\beta_k$ for all $k$.
I would like to ask:
QUESTION. Suppose $\binom{A}B_q\geq\binom{a}b_q, \binom{D}E_q\geq\binom{d}e_q$ and $\binom{A}B_q\binom{D}E_q, \binom{a}b_q\binom{d}e_q$ are two polynomials of equal degree, hence $\binom{A}B_q\binom{D}E_q-\binom{a}b_q\binom{d}e_q\geq0$. Also suppose the ratios
$$\frac{\binom{A}B_q}{\binom{d}e_q} \qquad \text{and} \qquad \frac{\binom{a}b_q}{\binom{D}E_q}$$
are actually polynomials in $q$. Is it true that the polynomial
$$\frac{\binom{A}B_q\binom{D}E_q-\binom{a}b_q\binom{d}e_q}{\binom{D}E_q\binom{d}e_q}\geq0\,?$$
