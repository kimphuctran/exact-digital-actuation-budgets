import Mathlib

namespace EDAB.Affine
open Finset

def signIndex (d x : ℤ) : Fin 3 := if x < -d then 0 else if x < 0 then 1 else 2

/-- Rational own-state part used for the real lower endpoint. For the upper
endpoint negate both the diagonal and this lower expression. -/
def peak (a r y : ℚ) : ℚ := -a * y - r * |y|

def pick (a r l h : ℚ) : ℚ :=
  if r ≤ a then l else if a ≤ -r then h else max l (min 0 h)

def own (a r α : ℚ) (d x : ℤ) : ℚ :=
  peak a r (pick a r (α*x) (α*(x+d : ℤ)))

theorem endpoint_linear (a r α : ℚ) (d : ℤ) (s : Fin 3)
    (k : ℤ) (hα : 0 ≤ α)
    (h : (∀ x, signIndex d x = s → x + k ≤ 0) ∨ (∀ x, signIndex d x = s → 0 ≤ x + k)) :
    ∃ c t : ℚ, ∀ x : ℤ, signIndex d x = s →
      peak a r (α*(x+k : ℤ)) = c + t*x := by
  rcases h with h | h
  · refine ⟨(-a+r)*α*k, (-a+r)*α, ?_⟩
    intro x hx
    have hh : α*(x+k : ℤ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by exact_mod_cast h x hx)
    rw [peak, abs_of_nonpos hh]
    push_cast
    ring
  · refine ⟨(-a-r)*α*k, (-a-r)*α, ?_⟩
    intro x hx
    have hh : 0 ≤ α*(x+k : ℤ) :=
      mul_nonneg hα (by exact_mod_cast h x hx)
    rw [peak, abs_of_nonneg hh]
    push_cast
    ring

theorem own_affine (a r α : ℚ) (d : ℤ) (s : Fin 3)
    (hα : 0 ≤ α) (hd : 0 ≤ d) :
    ∃ c t : ℚ, ∀ x : ℤ, signIndex d x = s → own a r α d x = c + t*x := by
  have negL (x : ℤ) (hx : signIndex d x = s) (hn : s ≠ 2) : x ≤ 0 := by
    unfold signIndex at hx
    split_ifs at hx <;> omega
  have posL (x : ℤ) (hx : signIndex d x = s) (hn : s = 2) : 0 ≤ x := by
    unfold signIndex at hx
    split_ifs at hx <;> omega
  have negH (x : ℤ) (hx : signIndex d x = s) (hn : s = 0) : x+d ≤ 0 := by
    unfold signIndex at hx
    split_ifs at hx <;> omega
  have posH (x : ℤ) (hx : signIndex d x = s) (hn : s ≠ 0) : 0 ≤ x+d := by
    unfold signIndex at hx
    split_ifs at hx <;> omega
  have hl := endpoint_linear a r α d s 0 hα (by
    by_cases hz : s = 2
    · exact Or.inr fun x hx => by simpa using posL x hx hz
    · exact Or.inl fun x hx => by simpa using negL x hx hz)
  have hh := endpoint_linear a r α d s d hα (by
    by_cases hz : s = 0
    · exact Or.inl fun x hx => negH x hx hz
    · exact Or.inr fun x hx => posH x hx hz)
  by_cases ha : r ≤ a
  · simpa only [own, pick, if_pos ha, add_zero] using hl
  by_cases hb : a ≤ -r
  · simpa only [own, pick, if_neg ha, if_pos hb] using hh
  by_cases hz : s = 0
  · obtain ⟨c, t, hp⟩ := hh
    refine ⟨c,t,?_⟩
    intro x hx
    have h1 : α*(x+d : ℤ) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hα (by exact_mod_cast negH x hx hz)
    have h2 : α*x ≤ α*(x+d : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast (show x ≤ x + d by omega)) hα
    rw [own, pick, if_neg ha, if_neg hb, min_eq_right h1, max_eq_right h2, hp x hx]
  have hpos (x : ℤ) (hx : signIndex d x = s) : 0 ≤ α*(x+d : ℤ) :=
    mul_nonneg hα (by exact_mod_cast posH x hx hz)
  by_cases hp : s = 2
  · obtain ⟨c, t, h⟩ := hl
    refine ⟨c,t,?_⟩
    intro x hx
    have h1 : 0 ≤ α*x := mul_nonneg hα (by exact_mod_cast posL x hx hp)
    rw [own, pick, if_neg ha, if_neg hb, min_eq_left (hpos x hx), max_eq_left h1]
    simpa only [add_zero] using h x hx
  · refine ⟨0,0,?_⟩
    intro x hx
    have h1 : α*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα (by exact_mod_cast negL x hx hp)
    rw [own, pick, if_neg ha, if_neg hb, min_eq_left (hpos x hx), max_eq_right h1]
    simp [peak]

variable {ι : Type*} [Fintype ι]

def loSum (A α : ι → ℚ) (d x : ι → ℤ) : ℚ :=
  ∑ j, min (A j * (α j * x j)) (A j * (α j * (x j + d j : ℤ)))

def hiSum (A α : ι → ℚ) (d x : ι → ℤ) : ℚ :=
  ∑ j, max (A j * (α j * x j)) (A j * (α j * (x j + d j : ℤ)))

theorem off_affine (A α : ι → ℚ) (d x : ι → ℤ) :
    loSum A α d x = (∑ j, min 0 (A j * α j * d j)) + ∑ j, (A j * α j) * x j := by
  unfold loSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  have he : A j * (α j * (x j + d j : ℤ)) = A j * α j * d j + A j * (α j * x j) := by
    push_cast
    ring
  rw [he]
  rcases le_total 0 (A j * α j * d j) with hh | hh
  · rw [min_eq_left (le_add_of_nonneg_left hh), min_eq_left hh]
    ring
  · rw [min_eq_right (add_le_of_nonpos_left hh), min_eq_right hh]
    ring

theorem upper_reflect (A α : ι → ℚ) (d x : ι → ℤ) :
    loSum (fun j => -A j) α d x = - hiSum A α d x := by
  unfold loSum hiSum
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [neg_mul, neg_mul]
  rcases le_total (A j * (α j * x j)) (A j * (α j * (x j + d j : ℤ))) with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg h)]
  · rw [max_eq_left h, min_eq_left (neg_le_neg h)]

def lower (i : ι) (a r b δ η W : ℚ) (A α : ι → ℚ) (d x : ι → ℤ) : ℚ :=
  (own a r (α i) (d i) (x i) - loSum A α d x - η + W) / b / δ

def upper (i : ι) (a r b δ η W : ℚ) (A α : ι → ℚ) (d x : ι → ℤ) : ℚ :=
  (-own (-a) r (α i) (d i) (x i) - hiSum A α d x + η - W) / b / δ

def onCell (d : ι → ℤ) (s : ι → Fin 3) (f : (ι → ℤ) → ℚ) : Prop :=
  ∃ c : ℚ, ∃ t : ι → ℚ, ∀ x : ι → ℤ, (∀ j, signIndex (d j) (x j) = s j) →
    f x = c + ∑ j, t j * x j

/-- A is the off-diagonal row with its own-coordinate entry set to zero.
The formula also allows a nonzero entry as an additional affine term. -/
theorem lower_affine (i : ι) (a r b δ η W : ℚ) (A α : ι → ℚ) (d : ι → ℤ) (s : ι → Fin 3)
    (hα : 0 ≤ α i) (hd : 0 ≤ d i) : onCell d s (lower i a r b δ η W A α d) := by
  classical
  obtain ⟨c, t, ht⟩ := own_affine a r (α i) (d i) (s i) hα hd
  refine ⟨(c - (∑ j, min 0 (A j * α j * d j)) - η + W) / b / δ,
    fun j => ((if i = j then t else 0) - A j * α j) / b / δ, ?_⟩
  intro x hx
  have he : (∑ j, (((if i = j then t else 0) - A j * α j) / b / δ) * (x j : ℚ)) =
      (t * x i - ∑ j, (A j * α j) * x j) / b / δ := by
    calc
      _ = ∑ j, (((if i = j then t else 0) * (x j : ℚ) - A j * α j * x j) / b / δ) := by
        refine Finset.sum_congr rfl ?_
        intro j _
        ring
      _ = _ := by
        rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib]
        simp [ite_mul]
  change lower i a r b δ η W A α d x = _
  rw [lower, ht _ (hx i), off_affine, he]
  ring

theorem upper_affine (i : ι) (a r b δ η W : ℚ) (A α : ι → ℚ) (d : ι → ℤ) (s : ι → Fin 3)
    (hα : 0 ≤ α i) (hd : 0 ≤ d i) : onCell d s (upper i a r b δ η W A α d) := by
  obtain ⟨c, t, ht⟩ := lower_affine i (-a) r b δ η W (fun j => -A j) α d s hα hd
  refine ⟨-c, fun j => -t j, ?_⟩
  intro x hx
  calc
    _ = -lower i (-a) r b δ η W (fun j => -A j) α d x := by
      rw [lower, upper, upper_reflect]
      ring
    _ = _ := by
      rw [ht x hx]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring

/-- The rational coefficients give the real affine formula needed by the
residue argument, with no change of the integer observation coordinates. -/
theorem cell_cast (d : ι → ℤ) (s : ι → Fin 3) (f : (ι → ℤ) → ℚ) (hf : onCell d s f) :
    ∃ c : ℚ, ∃ t : ι → ℚ, ∀ x : ι → ℤ, (∀ j, signIndex (d j) (x j) = s j) →
    (f x : ℝ) = (c : ℝ) + ∑ j, (t j : ℝ) * (x j : ℝ) := by
  obtain ⟨c,t,h⟩ := hf
  refine ⟨c,t,?_⟩
  intro x hx
  rw [h x hx]
  push_cast <;> rfl

end EDAB.Affine

#print axioms EDAB.Affine.endpoint_linear
#print axioms EDAB.Affine.own_affine
#print axioms EDAB.Affine.off_affine
#print axioms EDAB.Affine.upper_reflect
#print axioms EDAB.Affine.lower_affine
#print axioms EDAB.Affine.upper_affine
#print axioms EDAB.Affine.cell_cast
