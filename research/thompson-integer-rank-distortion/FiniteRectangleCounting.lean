import Mathlib

/-!
Finite counting and group algebra in the vertical rectangle argument.
The source fixes the geometric tests in Thompson's group. The lemmas below isolate
the count of relative positions and the count of conjugated abelian subgroups.

Source:
https://github.com/AlyciaBHZ/L4H-20261217-092806-D396-ThompsonQuasiIsometricIntegers/blob/679491aa1514e3c91a9035da1d51d28b1b209233/research/FiniteRectangle.tex
-/

namespace ThompsonIntegerRectangle

variable {H X T I : Type*} [Group H]

/-- A repeated tuple of relative positions gives a common nontrivial displacement
if the base path visits different positions at the selected times. -/
theorem exists_common_displacement [Fintype X] [Fintype T]
    (base : X) (position : X → T → H) (boundedSet : Finset H)
    (bounded : ∀ x t, (position base t)⁻¹ * position x t ∈ boundedSet)
    (baseInjective : Function.Injective (position base))
    (manyTimes : boundedSet.card ^ Fintype.card X < Fintype.card T) :
    ∃ (i j : T) (b : H), i ≠ j ∧ b ≠ 1 ∧
      ∀ x, position x i * (position x j)⁻¹ = b := by
  classical
  let code (t : T) (x : X) : ↥boundedSet :=
    ⟨(position base t)⁻¹ * position x t, bounded x t⟩
  have notInjective : ¬ Function.Injective code := by
    intro injective
    have count := Fintype.card_le_of_injective code injective
    simp only [Fintype.card_fun, Fintype.card_coe] at count
    exact (not_le_of_gt manyTimes) count
  obtain ⟨i, j, repeated, different⟩ := Function.not_injective_iff.mp notInjective
  refine ⟨i, j, position base i * (position base j)⁻¹, different, ?_, ?_⟩
  · exact fun one => different (baseInjective (mul_inv_eq_one.mp one))
  · intro x
    have same : (position base i)⁻¹ * position x i =
        (position base j)⁻¹ * position x j :=
      congrArg Subtype.val (congrFun repeated x)
    have scaled := congrArg (fun p => position base i * p * (position x j)⁻¹) same
    convert scaled using 1 <;> group

/-- Sampling every `gap + 1` steps gives an explicit finite horizon for the
common displacement, without assuming that any path stays in its coset forever. -/
theorem exists_common_displacement_within [Fintype X]
    (base : X) (position : X → ℕ → H) (boundedSet : Finset H) (gap : ℕ)
    (bounded : ∀ x t, t ≤ boundedSet.card ^ Fintype.card X * (gap + 1) →
      (position base t)⁻¹ * position x t ∈ boundedSet)
    (separated : ∀ i j, j ≤ boundedSet.card ^ Fintype.card X * (gap + 1) →
      i + gap < j → position base i ≠ position base j) :
    ∃ (i j : ℕ) (b : H), i + gap < j ∧ j ≤ boundedSet.card ^ Fintype.card X * (gap + 1) ∧
      b ≠ 1 ∧ ∀ x, position x i * (position x j)⁻¹ = b := by
  let count := boundedSet.card ^ Fintype.card X
  let time (i : Fin (count + 1)) := i.val * (gap + 1)
  have timeBound (i : Fin (count + 1)) : time i ≤ count * (gap + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)
  have timeGap {i j : Fin (count + 1)} (lt : i < j) : time i + gap < time j := by
    have bound := Nat.mul_le_mul_right (gap + 1) (Nat.succ_le_of_lt lt)
    rw [Nat.succ_mul] at bound
    exact lt_of_lt_of_le (by dsimp [time]; omega) bound
  have injective : Function.Injective (fun i => position base (time i)) := by
    intro i j eq
    by_contra different
    rcases lt_or_gt_of_ne different with lt | gt
    · exact separated _ _ (timeBound j) (timeGap lt) eq
    · exact separated _ _ (timeBound i) (timeGap gt) eq.symm
  obtain ⟨i, j, b, different, nontrivial, common⟩ :=
    exists_common_displacement base (fun x i => position x (time i)) boundedSet
      (fun x i => bounded x _ (timeBound i)) injective (by simp [count])
  rcases lt_or_gt_of_ne different with lt | gt
  · exact ⟨time i, time j, b, timeGap lt, timeBound j, nontrivial, common⟩
  · refine ⟨time j, time i, b⁻¹, timeGap gt, timeBound i, inv_ne_one.mpr nontrivial, fun x => ?_⟩
    simpa only [mul_inv_rev, inv_inv] using congrArg Inv.inv (common x)

/-- A displacement between two positions of a left coset stays in its subgroup
when conjugated back by any other position in that coset. -/
theorem displacement_mem_subgroup (A : Subgroup H) (anchor first last another : H)
    (firstMem : anchor⁻¹ * first ∈ A) (lastMem : anchor⁻¹ * last ∈ A)
    (anotherMem : anchor⁻¹ * another ∈ A) :
    another⁻¹ * (first * last⁻¹) * another ∈ A := by
  have witness := A.mul_mem
    (A.mul_mem (A.inv_mem anotherMem) (A.mul_mem firstMem (A.inv_mem lastMem))) anotherMem
  convert witness using 1
  group

/-- A family of pairwise noncommuting elements can occupy at most one position
for each generating subset and correction. -/
theorem card_le_possible_abelian_cosets [Fintype I] (elements : I → H)
    (noncommuting : Pairwise fun i j => ¬ Commute (elements i) (elements j))
    (generators corrections : Finset H)
    (covered : ∀ i, ∃ seed : Finset H, seed ⊆ generators ∧
      ∃ shift ∈ corrections,
        (∀ a ∈ Subgroup.closure (seed : Set H), ∀ b ∈ Subgroup.closure (seed : Set H),
          Commute a b) ∧
        shift * elements i * shift⁻¹ ∈ Subgroup.closure (seed : Set H)) :
    Fintype.card I ≤ 2 ^ generators.card * corrections.card := by
  classical
  choose seed subset shift shift_mem abelian membership using covered
  let options := generators.powerset.product corrections
  let code (i : I) : ↥options := ⟨(seed i, shift i), Finset.mem_product.mpr
    ⟨Finset.mem_powerset.mpr (subset i), shift_mem i⟩⟩
  have injective : Function.Injective code := by
    intro i j eq
    have sameSeed : seed i = seed j := congrArg (fun v => v.val.1) eq
    have sameShift : shift i = shift j := congrArg (fun v => v.val.2) eq
    by_contra different
    apply noncommuting different
    have both := membership j
    rw [← sameSeed, ← sameShift] at both
    have commute := abelian i _ (membership i) _ both
    change _ * _ = _ * _ at commute
    change elements i * elements j = elements j * elements i
    have unshifted := congrArg (fun x => (shift i)⁻¹ * x * shift i) commute
    convert unshifted using 1 <;> group
  have count := Fintype.card_le_of_injective code injective
  simpa [options, Finset.card_product, Finset.card_powerset] using count

#print axioms exists_common_displacement_within
#print axioms displacement_mem_subgroup
#print axioms card_le_possible_abelian_cosets

end ThompsonIntegerRectangle
