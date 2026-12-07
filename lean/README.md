# An exceptional set for sums of polynomial primes of adjacent degrees

## Main theorem

For each integer $`n \ge 2`$, let $`E_n`$ be the set of monic polynomials $`F`$ of degree $`n`$ in $`\mathbb F_3[t]`$ that cannot be written as the sum of two monic irreducible polynomials of degrees $`n-1`$ and $`n`$, respectively. Then

```math
|E_n| \le \min\{3^n,\ 3^{90}n^3\sqrt{3^n}\}.
```

## Build

The Lean endpoint is `AdjacentDegreeExceptionalSet.exceptional_set_sqrt_bound`. The exact toolchain and Mathlib revisions are pinned.

```sh
sha256sum -c SOURCE-SHA256SUMS
lake -R -Kstrict=true build Solution SolutionAxioms
lake -R build Challenge
lake env leanchecker Solution
lake comparator
```

## Statement correspondence

The theorem quantifies over natural numbers `n` with `2 ≤ n` over `ZMod 3`. The predicate `AdjacentDegreeExceptionalSet.Exceptional.ExceptionalSetBound` counts monic targets whose representation count is zero. The count filters monic irreducibles of degrees `n-1` and `n`, and the Lean cardinality is cast to the reals before applying the minimum bound. The large-degree estimate uses the floor `N/60`, variance coefficient `75`, and parameters `N = 180`, `H = 1`, yielding the coefficient `3^90`.
