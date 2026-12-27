# Real-zero thresholds for Appell polynomials and finite free powers

[Manuscript, 23 pages](thresholds.pdf) · [TeX](thresholds.tex) · [Lean statements](Statements.lean) · [Verification record](verification.txt) · [Exact checks](checks.txt)

We study the Appell polynomials with generating function

$$
\sum_{n\ge0} P_{n,t}(x) z^n/n!
 = \exp(xz-tK(z/\sqrt t)),\qquad
 K(z)=z^2/2+\sum_{k\ge3}a_k z^k/k.
$$

Let $T_n$ be the supremum of zero and all **positive real** times $t$ for which $P_{n,t}$ has a nonreal zero. Write $L_n=\max_{3\le k\le n}|a_k|^{1/(k-2)}$.

## Results

* For any real formal series as above and $n\ge3$, Theorem 1 proves
  $$c n L_n^2\le T_n\le(2^{1/3}-1)^{-3}\sqrt{(n-1)(n-2)}\,L_n^2.$$
  The upper constant is optimal uniformly over degrees and finite coefficient lists, including those realized by bounded laws that may vary with $n$.
* For a fixed standardized non-Gaussian law with moment generating function finite near zero, $K$ is its log moment generating function and $T_n$ has linear order. Section 5 gives an upper constant below $28$ using $L=\sup_n L_n$. A bounded law requires a constant above $14.2$. The best constant for fixed laws remains open in this work.
* Integer times have different behavior. The least positive integer starting an admissible integer tail in degree $n$ is identically one if $\exp(-K)$ belongs to the Laguerre–Pólya class and has linear order otherwise. Section 7 also covers the simple-zero variant.
* A comparison of Taylor polynomial zero counts yields rigidity for varying powers. When all-degree admissible parameters form a lattice, Theorem 17 determines the exponential scale of the full window of admissibility around any sublinear sequence of lattice points. Theorem 18 treats isolation for a finite product without a Gaussian factor.

## The conjecture and prior work

The real-time result supplies the lower bound in [Alkan and Anaç, Conjecture 6.1](https://as-proceeding.com/index.php/ijanser/article/download/3309/3143/6384#page=11), using the real parameter in equation (2). Their numerical experiment uses integers. [Shmalo, Theorem 6](https://github.com/yspennstate/uniform-root-bounds-in-the-finite-free-central-limit-theorem/blob/1cde7a20438a701cb523aea041d05e176fc99e49/uniform-root-bounds-in-the-finite-free-central-limit-theorem.tex#L298-L307) proves a linear upper bound and [open problem 4](https://github.com/yspennstate/uniform-root-bounds-in-the-finite-free-central-limit-theorem/blob/1cde7a20438a701cb523aea041d05e176fc99e49/uniform-root-bounds-in-the-finite-free-central-limit-theorem.tex#L597-L605) asks for the general lower bound. The [archived source](https://doi.org/10.5281/zenodo.25533307) is dated 22 December 2026.

Section 1.1 distinguishes the all-degree Jensen criterion, Schoenberg's representation and prior results on Appell zero measures from the use of *varying* sublinear powers. Section 6 gives an inverse Cauchy transform for proportional admissible times. No claim is made about a global limit for nonreal zeros.

## Formal scope

[Symbols.lean](Symbols.lean) uses the undilated polynomial $\exp(-tK(D))X^n$. The paper gives the positive dilation relating this polynomial to $P_{n,t}$. `Admissible` means a factorization over the reals with multiplicity. `Good` includes separability.

| Formal result | Content |
|---|---|
| [`real_tail_lower`](AppellThreshold.lean) | Every eventual real-rooted tail starts at least linearly in $n$ once one higher coefficient is nonzero. |
| [`grid_obstruction`](Statements.lean) | The $n+1$ times $m(1+j/n)$ suffice to imply the lower bound in the full scale. |
| [`upper_at_scale`](Statements.lean) | At and above $(2^{1/3}-1)^{-3}nL_n^2$, positive times give simple real roots. |
| [`universal_threshold` and `linear_threshold`](Statements.lean) | Two-sided bounds on the supremum, for formal finite data and for one fixed series with geometric coefficient growth. |

Appendix A explains the interlacing proof used for the formal upper bound and the small absolute constant used for the lower bound. The probabilistic interpretation, improved finite-degree factor, sharpness, arithmetic classification, and interval width results are written arguments outside this formalization.

## Reproduction

Use Lean 4.36.0 and the following mathlib revision. With Git, elan and the toolchain available, run from this directory on Linux.

```bash
git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(cd mathlib && lake exe cache get)
bash verify.sh "$PWD/mathlib"
```

The script also accepts a Lean project containing that checkout under `.lake/packages/mathlib`. Optional replay uses a built [Lean4Lean checkout](https://github.com/digama0/lean4lean/tree/d0d21c1f65677ea6b6cbf302e3c5f4b5d55c1436), `leanexport` (format 3.1.0), `leanchecker` and `nanoda_bin` 0.4.17 on the search path.

```bash
LEAN4LEAN_DIR="$PWD/lean4lean" EXPORT=1 bash verify.sh "$PWD/mathlib"
```

[appell_check.py](appell_check.py) runs offline on Python 3.10 or newer with only the standard library. Use ordinary mode with assertions enabled. The checks include the rational certificate in Section 5, finite Hankel obstructions and integer interval arithmetic on an entire interval in degree 512. Floating point and decimal calculations select witnesses and format output. The decisive checks use exact arithmetic.

```bash
python3 -B appell_check.py
tectonic thresholds.tex
```

Run `sha256sum -c SHA256SUMS` on the original checkout before rebuilding. PDF bytes may depend on the local TeX installation.

## Status

Anonymous research draft of 27 December 2026. AI assisted with the mathematics, writing, literature search and checks. No external peer review has taken place. A search of public literature cannot guarantee historical priority.
