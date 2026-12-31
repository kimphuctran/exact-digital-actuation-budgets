import Mathlib
namespace EDAB.Precision
open Finset
variable {ι : Type} [Fintype ι]

def price (w : ι → ℚ) (k : ι → ℕ) : ℚ := ∑ i, w i * k i

theorem cost_bound (w : ι → ℚ) (hw : ∀ i, 0 < w i) (k : ι → ℕ) (B : ℚ)
    (h : price w k ≤ B) (i : ι) : k i ≤ ⌊B / w i⌋₊ := by
  apply Nat.le_floor
  apply (le_div_iff₀ (hw i)).2
  rw [mul_comm]
  exact le_trans (Finset.single_le_sum (f := fun j => w j * (k j : ℚ))
    (fun j _ => mul_nonneg (hw j).le (Nat.cast_nonneg _)) (Finset.mem_univ i)) h

omit [Fintype ι] in
theorem capped_iff (ok : (ι → ℕ) → Prop) (nested : ∀ a b, a ≤ b → ok a → ok b)
    (cap : ι → ℕ) : (∃ k, k ≤ cap ∧ ok k) ↔ ok cap := by
  constructor
  · rintro ⟨k, hk, ho⟩
    exact nested k cap hk ho
  · intro h
    exact ⟨cap, le_rfl, h⟩

theorem optimum (w : ι → ℚ) (hw : ∀ i, 0 < w i) (feasible : (ι → ℕ) → Prop)
    (seed : ι → ℕ) (hs : feasible seed) :
    ∃ k, feasible k ∧ (∀ t, feasible t → price w k ≤ price w t) ∧
      ∀ i, k i ≤ ⌊price w seed / w i⌋₊ := by
  classical
  let bound := fun i => ⌊price w seed / w i⌋₊
  let S := (Fintype.piFinset fun i => Finset.range (bound i + 1)).filter feasible
  have inside : ∀ t, feasible t → price w t ≤ price w seed → t ∈ S := by
    intro t ht hb
    apply Finset.mem_filter.mpr
    refine ⟨?_, ht⟩
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr
      (Nat.lt_succ_of_le (cost_bound w hw t _ hb i))
  have hs' := inside seed hs le_rfl
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image S (price w) ⟨seed, hs'⟩
  refine ⟨k, (Finset.mem_filter.mp hk).2, ?_, cost_bound w hw k _ (hmin seed hs')⟩
  intro t ht
  rcases le_total (price w t) (price w seed) with le | ge
  · exact hmin t (inside t ht le)
  · exact le_trans (hmin seed hs') ge

#print axioms EDAB.Precision.cost_bound
#print axioms EDAB.Precision.capped_iff
#print axioms EDAB.Precision.optimum
end EDAB.Precision
