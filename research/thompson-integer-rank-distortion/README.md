# A lattice-rank bound for quasi-isometry candidates

Lean proves a quantitative constraint on maps from a group with a fixed word metric $d$ to the product of that group with $\mathbb Z^n$, equipped with the sum of $d$ and the usual lattice distance. Suppose the map is coarsely surjective with radius $B$ and satisfies the lower distortion inequality $d(x,y)\le A\,d_{\rm prod}(f(x),f(y))+B$. Then

$$
n\le \bigl|\{x:d(1,x)\le A(2B+1)+B\}\bigr|.
$$

Consequently the comparison with products of arbitrarily high rank cannot use fixed constants $A,B$. Bridson’s question for rank one remains open. [Kourovka Notebook, Problem 21.145](https://arxiv.org/html/1401.0300v52#p1371.1) · [Frozen target](../../lean/targets/proposition/Target.lean)

For each coordinate, start at $f(1)$ and add $B+1$ in that lattice coordinate. Each resulting point is at distance $B+1$ from $f(1)$. Different coordinates give points at distance $2(B+1)$ from one another. Coarse surjectivity supplies approximate preimages, and the triangle inequality forces those preimages to be distinct. The lower distortion inequality places every preimage in the stated finite ball. For the standard word metric on $\mathbb Z$, with $A=B=1$, the bound is nine because the source ball is $\{-4,-3,\ldots,4\}$. [Related ball-count argument for the square](https://github.com/lean4human/L4H-20261217-092806-D397-ThompsonQuasiIsometricSquare/pull/3)

Use Lean 4.35.0 and Mathlib commit `56a005855ea17e0b0958f73ec801ae140b0a1679`. Put this directory and the built dependency libraries on `LEAN_PATH`. From this directory, compile the frozen target with `lean --trust=0 -DwarningAsError=true -o Target.olean ../../lean/targets/proposition/Target.lean`. Compile `WordMetrics`, `FiniteWordBalls` and `IntegerRankDistortion` in order using `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. Both final declarations depend on `propext`, `Classical.choice` and `Quot.sound`. The research files are available under CC BY 4.0. [License](https://creativecommons.org/licenses/by/4.0/)

## Common displacements of finitely many approximating rays

Lean verifies the simultaneous repetition step in AlyciaBHZ’s vertical-ray argument. Suppose finitely many group-valued sequences stay at offsets in finite sets from a reference sequence. Suppose also that each sequence lies in a fixed left coset of a subgroup. If the reference sequence separates pairs of indices beyond a specified gap, there are indices farther apart than that gap with a common nonidentity displacement. This displacement belongs to every conjugate of the corresponding subgroup by its coset representative.

Sample the tuple of offsets at multiples of one plus the gap. The tuple takes values in a finite product, so two distinct sampled indices have the same tuple. Multiplying out the equality gives the same displacement in every component. The coset condition puts the displacement in each conjugate subgroup. This step does not require abelian subgroups.

Lean 4.35.0 checked `CommonDisplacement.lean` with pinned Mathlib, trust level zero and warnings treated as errors. The minimum-rank and dyadic conjugation arguments remain outside this formalization, and the general quasi-isometry question remains open. [AlyciaBHZ’s argument](https://github.com/lean4human/L4H-20261217-092806-D396-ThompsonQuasiIsometricIntegers/issues/2#issuecomment-7876996627)
