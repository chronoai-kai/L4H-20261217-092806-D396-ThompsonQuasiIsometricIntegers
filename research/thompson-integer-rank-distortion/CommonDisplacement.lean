import Target
import Mathlib.Tactic.Group
import Mathlib.SetTheory.Cardinal.Finite

namespace ThompsonVertical

/-- A sequence of finitely many simultaneous finite offsets repeats arbitrarily far apart. -/
private theorem repeat_over_gap {Q : Type*} [Finite Q] (code : ℕ → Q) (gap : ℕ) :
    ∃ n m, n + gap < m ∧ code n = code m := by
  let sample (n : ℕ) := code (n * (gap + 1))
  have collision : ∃ a b : ℕ, a ≠ b ∧ sample a = sample b := by
    by_contra! noCollision
    have injective : Function.Injective sample := by
      intro a b same
      by_contra distinct
      exact noCollision a b distinct same
    let : Finite ℕ := Finite.of_injective sample injective
    exact not_finite ℕ
  obtain ⟨a, b, distinct, same⟩ := collision
  have ordered : ∃ i j, i < j ∧ sample i = sample j := by
    rcases lt_or_gt_of_ne distinct with less | greater
    · exact ⟨a, b, less, same⟩
    · exact ⟨b, a, greater, same.symm⟩
  obtain ⟨i,j,less,matching⟩ := ordered
  refine ⟨i * (gap + 1), j * (gap + 1), ?_, matching⟩
  have h := Nat.mul_le_mul_right (gap + 1) (show i + 1 ≤ j from less)
  rw [Nat.add_mul, one_mul] at h
  omega

/-- Bounded differences for finitely many sequences force an arbitrarily long common
displacement. If the sequences lie in fixed left cosets, the displacement belongs to all
corresponding conjugate subgroups. -/
theorem exists_common_displacement {G ι : Type*} [Group G] [Finite ι]
    (y : ι → ℕ → G) (reference : ι) (offsets : ι → Set G)
    (finiteOffsets : ∀ i, (offsets i).Finite)
    (bounded : ∀ i n, (y reference n)⁻¹ * y i n ∈ offsets i)
    (p : ι → G) (A : ι → Subgroup G)
    (coset : ∀ i n, (p i)⁻¹ * y i n ∈ A i)
    (gap : ℕ) (separated : ∀ n m, n + gap < m → y reference n ≠ y reference m) :
    ∃ n m, n + gap < m ∧ ∃ d : G, d ≠ 1 ∧
      ∀ i, y i m * (y i n)⁻¹ = d ∧ d ∈ (A i).map (MulAut.conj (p i)) := by
  let offsetFinite (i : ι) : Finite (offsets i) := (finiteOffsets i).to_subtype
  let code (n : ℕ) (i : ι) : offsets i := ⟨(y reference n)⁻¹ * y i n, bounded i n⟩
  obtain ⟨n,m,far,repeated⟩ := repeat_over_gap code gap
  let d := y reference m * (y reference n)⁻¹
  have dne : d ≠ 1 := by
    intro one
    apply separated n m far
    exact (mul_inv_eq_one.mp one).symm
  refine ⟨n,m,far,d,dne,?_⟩
  intro i
  have eq : (y reference n)⁻¹ * y i n = (y reference m)⁻¹ * y i m :=
    congrArg Subtype.val (congrFun repeated i)
  have displacement : y i m * (y i n)⁻¹ = d := by
    calc
      _ = y reference m * ((y reference m)⁻¹ * y i m) * (y i n)⁻¹ := by group
      _ = d := by rw [← eq]; dsimp only [d]; group
  refine ⟨displacement, ?_⟩
  rw [← displacement]
  refine ⟨(p i)⁻¹ * y i m * ((p i)⁻¹ * y i n)⁻¹,
    (A i).mul_mem (coset i m) ((A i).inv_mem (coset i n)), ?_⟩
  change p i * ((p i)⁻¹ * y i m * ((p i)⁻¹ * y i n)⁻¹) * (p i)⁻¹ = _
  group

end ThompsonVertical

#print axioms ThompsonVertical.exists_common_displacement
