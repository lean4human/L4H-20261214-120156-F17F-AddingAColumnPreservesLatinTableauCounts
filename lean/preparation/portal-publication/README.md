# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Latin tableau counts after adding a column (Daugherty et al., Conjecture 6.2)

## Original statement

    Let $\mu$ be any partition with $h=\ell(\mu)$ parts. For an integer column height $k$ with $h\le k\le h+1$, set $\lambda=(1)^k+\mu$, where $(1)^k$ has $k$ parts equal to $1$. The sum is componentwise with missing parts taken as zero. For $k=h$ this lengthens each row by one box. For $k=h+1$ it also appends a bottom row of length $1$. Show that
    
    $$\operatorname{LT}(\lambda)\ge \operatorname{LT}(\mu).$$

## Source or original work

    Spencer Daugherty, Michaela Fahnestock, Shawn Huxtable, Michael Larson, Nourah Al Munayes, and Storey Peacock, Counting and Constructing Latin Tableaux, arXiv:2610.29291v1 (21 October 2026). Section 6, Conjecture 6.2, printed and PDF page 12.

## Definitions and assumptions

    A partition is a finite weakly decreasing sequence of positive integers, with the empty partition allowed. For a partition $\nu$, $\operatorname{LT}(\nu)$ counts all Latin tableaux of shape $\nu$ and conjugate type $\nu^\prime$. Fill the fixed cells of the left-aligned diagram of $\nu$ with integers, using each positive integer $s$ exactly $\nu^\prime_s=\#\{i:\nu_i\ge s\}$ times, and using no nonpositive integers. Entries are distinct within each row and each column. Equivalently, row $i$ contains exactly $1,\ldots,\nu_i$, and each column has distinct entries. Each distinct filling of the fixed cells is counted once.
