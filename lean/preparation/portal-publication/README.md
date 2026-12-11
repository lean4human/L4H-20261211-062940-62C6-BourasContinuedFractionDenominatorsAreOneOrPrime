# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bouras’s first conjecture on continued fraction denominators in OEIS A372763

## Original statement

    For each natural number $n\ge 3$, define rational tails in descending order by
    
    $$t_n=n+5,\qquad t_k=k-\frac{k+1}{t_{k+1}}\quad(k=n-1,\ldots,2).$$
    
    Let $a(n)$ be the positive denominator of $1/t_2$ in lowest terms. The conjecture asserts that
    
    $$\forall n\in\mathbb{N},\quad n\ge 3\implies \bigl(a(n)=1\lor\operatorname{Prime}(a(n))\bigr).$$

## Source or original work

    Mohammed Bouras, On-Line Encyclopedia of Integer Sequences entry A372763, Conjecture One in Comments. The Name and Offset fields specify the sequence and its starting index.

## Definitions and assumptions

    The index is a natural number at least three. The continued fraction is evaluated over the rational numbers.
