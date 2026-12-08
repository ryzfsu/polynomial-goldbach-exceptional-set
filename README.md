# An exceptional set for sums of polynomial primes of adjacent degrees

Ruiyi Zhang

DOI: [10.5281/zenodo.24946072](https://doi.org/10.5281/zenodo.24946072)  
Lean (Palomar): [PALOMAR-2026-12-08-000014](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000014), verified at commit
[`91ff3d1dcba81276905d40a125658dbd181f2ac3`](https://github.com/ryzfsu/polynomial-goldbach-exceptional-set/tree/91ff3d1dcba81276905d40a125658dbd181f2ac3) of the `palomar` branch
(its Lean files are identical to [`lean/`](lean/) on `main`)  
Lean: [source and build instructions](lean/README.md).

The paper counts the exceptions to an adjacent-degree prime sum over the field with three elements. The Lean formalization proves the bound with explicit constants for every degree in the theorem.

**Background.** Pollack (IJNT 2011, Theorem 1.2) obtains an exceptional set of square-root size for sums c1 P + c2 Q of two primes of the same degree with fixed nonzero scalars, over finite fields including odd characteristic. Bender and Pollack (arXiv:0912.1702, Theorem 1.1) treat monic summands of adjacent degrees over odd fields and give a pointwise asymptotic in a range where the field grows. Effinger and Hayes give the classical additive theory over polynomial rings. This work fixes the field with three elements and both leading coefficients equal to one, and proves an exceptional-set bound of square-root size with explicit constants for every degree n >= 2.

## Main theorem

For each integer $`n \ge 2`$, let $`E_n`$ be the set of monic polynomials $`F`$ of degree $`n`$ in $`\mathbb F_3[t]`$ that cannot be written as the sum of two monic irreducible polynomials of degrees $`n-1`$ and $`n`$, respectively. Then

```math
|E_n| \le \min\{3^n,\ 3^{90}n^3\sqrt{3^n}\}.
```

## Lean

The Palomar registry entry [PALOMAR-2026-12-08-000014](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-08-000014) registers commit 91ff3d1dcba81276905d40a125658dbd181f2ac3 of the `palomar` branch.

The formalization uses Lean 4.35.0 and the Mathlib revision pinned in the manifest. Build instructions are in the [Lean package](lean/). The main theorem depends on `propext`, `Classical.choice`, and `Quot.sound`.

| Manuscript | Lean declaration |
| --- | --- |
| Theorem 1.1 | `AdjacentDegreeExceptionalSet.exceptional_set_sqrt_bound` |
| Statement of Theorem 1.1 | `AdjacentDegreeExceptionalSet.Exceptional.ExceptionalSetBound` |
| Fourier error transfer | `AdjacentDegreeExceptionalSet.Exceptional.variance_bound_of_fourier_errors` |
| Counting exceptional targets | `AdjacentDegreeExceptionalSet.Exceptional.ternary_exception_count_of_bessel` |

## Citation

Ruiyi Zhang (2026). *An exceptional set for sums of polynomial primes of adjacent degrees*. Preprint, Zenodo. https://doi.org/10.5281/zenodo.24946072

```bibtex
@misc{zhang2026exceptionalpolynomial,
  author = {Zhang, Ruiyi},
  title = {An exceptional set for sums of polynomial primes of adjacent degrees},
  year = {2026},
  publisher = {Zenodo},
  note = {Preprint},
  doi = {10.5281/zenodo.24946072},
  url = {https://doi.org/10.5281/zenodo.24946072}
}
```

## License

The manuscript is licensed under [CC BY 4.0](LICENSES/CC-BY-4.0.txt). The Lean formalization is licensed under [Apache-2.0](LICENSES/Apache-2.0.txt).
