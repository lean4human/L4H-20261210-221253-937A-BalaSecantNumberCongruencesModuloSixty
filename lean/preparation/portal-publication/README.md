# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bala’s modulo 60 congruences for the Euler secant numbers

## Original statement

    Let $a(m)$ be the Euler secant numbers in OEIS A000364. The two congruences are
    
    $$
    \begin{aligned}
    a(2n) &\equiv 5 \pmod{60} &&\text{for every integer } n\ge 1,\\
    a(2n+1) &\equiv 1 \pmod{60} &&\text{for every integer } n\ge 0.
    \end{aligned}
    $$

## Source or original work

    Peter Bala posed these congruences in the FORMULA section of OEIS A000364 on July 26, 2013. In the same section on March 23, 2022, Charles R. Greathouse IV explained that they follow from results of Stern modulo four and Knuth and Buckholtz modulo three and five.

## Definitions and assumptions

    The index $m$ ranges over the nonnegative integers. The integer sequence $a$ has the formal exponential generating function
    
    $$
    \sum_{m=0}^{\infty} a(m)\frac{x^{2m}}{(2m)!}=\sec x=\frac{1}{\cos x}.
    $$
    
    Equivalently, multiplying by the formal series for the cosine gives the defining recurrence
    
    $$
    a(0)=1,\qquad
    a(m)=\sum_{j=1}^{m}(-1)^{j+1}\binom{2m}{2j}\,a(m-j)
    \quad(m\ge 1).
    $$
