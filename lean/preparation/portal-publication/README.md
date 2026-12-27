# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Is the difference of these two polynomial quotients of Gaussian binomials coefficientwise nonnegative?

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
