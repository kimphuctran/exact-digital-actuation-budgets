import Mathlib

/-! Clearing denominators from rational affine row data.
NatScaled is definitionally the same predicate as EDAB.Cutoff.Scaled.
All finite coefficient families may be indexed by arbitrary finite types. -/
namespace EDAB.Scales

noncomputable section

def Signed (D : ℕ) (x : ℝ) : Prop := ∃ m : ℤ, x * (D : ℝ) = (m : ℝ)
def NatScaled (D : ℕ) (x : ℝ) : Prop := ∃ m : ℕ, x * (D : ℝ) = (m : ℝ)

variable {D H : ℕ} {x y : ℝ}

theorem Signed.widen (hx : Signed D x) (dv : D ∣ H) : Signed H x := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨k, rfl⟩ := dv
  refine ⟨m * (k : ℤ), ?_⟩
  push_cast
  rw [← mul_assoc, hm]

theorem clear_rat (q : ℚ) (dv : q.den ∣ D) : Signed D (q : ℝ) := by
  refine Signed.widen (D := q.den) ⟨q.num, ?_⟩ dv
  have hn : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_nz
  rw [Rat.cast_def, div_mul_cancel₀ _ hn]

theorem Signed.nat (hx : Signed D x) (px : 0 ≤ x) : NatScaled D x := by
  obtain ⟨m, hm⟩ := hx
  have hm0 : (0 : ℝ) ≤ m := by rw [← hm]; exact mul_nonneg px (Nat.cast_nonneg D)
  have pm : 0 ≤ m := by exact_mod_cast hm0
  refine ⟨m.toNat, hm.trans ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg pm]

theorem clear_nonnegative (q : ℚ) (hq : 0 ≤ q) (dv : q.den ∣ D) :
    NatScaled D (q : ℝ) :=
  (clear_rat q dv).nat (by exact_mod_cast hq)

theorem Signed.add (hx : Signed D x) (hy : Signed D y) : Signed D (x+y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  exact ⟨a+b, by rw [add_mul, ha, hb, Int.cast_add]⟩

theorem Signed.neg (hx : Signed D x) : Signed D (-x) := by
  obtain ⟨m, hm⟩ := hx
  exact ⟨-m, by rw [neg_mul, hm, Int.cast_neg]⟩

theorem Signed.min (hx : Signed D x) (hy : Signed D y) : Signed D (min x y) := by
  rcases le_total x y with h | h
  · rwa [min_eq_left h]
  · rwa [min_eq_right h]

theorem Signed.max (hx : Signed D x) (hy : Signed D y) : Signed D (max x y) := by
  rcases le_total x y with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

theorem Signed.abs (hx : Signed D x) : NatScaled D |x| := by
  rw [abs_eq_max_neg]
  exact (hx.max hx.neg).nat (by rw [← abs_eq_max_neg]; exact abs_nonneg _)

theorem Signed.int_mul (hx : Signed D x) (z : ℤ) : Signed D (x * (z : ℝ)) := by
  obtain ⟨m, hm⟩ := hx
  refine ⟨m*z, ?_⟩
  rw [Int.cast_mul, ← hm]
  ring

variable {ι J : Type} [Fintype ι] [Fintype J]

theorem clear_sum {f : ι → ℝ} (hf : ∀ i, Signed D (f i)) : Signed D (∑ i, f i) := by
  unfold Signed at *
  choose m hm using hf
  refine ⟨∑ i, m i, ?_⟩
  rw [Finset.sum_mul, Int.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hm i

/-- An intercept and integer-indexed slopes use physical input units. -/
theorem affine (b : ℚ) (a : J → ℚ) (l : J → ℤ)
    (hb : b.den ∣ D) (ha : ∀ j, (a j).den ∣ D) :
    Signed D ((b : ℝ) + ∑ j, (a j : ℝ) * (l j : ℝ)) :=
  (clear_rat b hb).add (clear_sum fun j => (clear_rat (a j) (ha j)).int_mul (l j))

theorem capped (U : ℚ) (hu : U.den ∣ D) (hx : Signed D x) (hy : Signed D y) :
    Signed D (max x (-(U : ℝ))) ∧ Signed D (min y (U : ℝ)) :=
  ⟨hx.max (clear_rat U hu).neg, hy.min (clear_rat U hu)⟩

theorem near_scale (hx : Signed D x) (hy : Signed D y) :
    NatScaled D (max 0 (max x (-y))) :=
  ((show Signed D 0 from ⟨0, by simp⟩).max (hx.max hy.neg)).nat (le_max_left _ _)

theorem magnitude_scales (hx : Signed D x) (hy : Signed D y)
    (ok : max 0 (max x (-y)) ≤ (if x ≤ y then max (-x) y else -1)) :
    NatScaled D (max 0 (max x (-y))) ∧
    NatScaled D (if x ≤ y then max (-x) y else -1) := by
  refine ⟨near_scale hx hy, ?_⟩
  have h := (le_max_left 0 (max x (-y))).trans ok
  by_cases hxy : x ≤ y
  · rw [if_pos hxy] at h ⊢
    exact (hx.neg.max hy).nat h
  · rw [if_neg hxy] at h
    linarith

theorem weighted (d : ι → ℕ) (g : ι → ℚ) (v : ι → ℝ)
    (hg : ∀ i, 0 ≤ g i) (hv : ∀ i, NatScaled (d i) (v i))
    (dv : ∀ i, d i * (g i).den ∣ H) :
    NatScaled H (∑ i, (g i : ℝ) * v i) := by
  have term : ∀ i, ∃ m : ℕ, (g i : ℝ) * v i * H = (m : ℝ) := by
    intro i
    obtain ⟨m, hm⟩ := hv i
    obtain ⟨z, hz⟩ := clear_nonnegative (g i) (hg i) (dvd_refl _)
    obtain ⟨k, hk⟩ := dv i
    refine ⟨z*m*k, ?_⟩
    rw [hk]
    push_cast
    rw [← hm, ← hz]
    ring
  choose m hm using term
  refine ⟨∑ i, m i, ?_⟩
  rw [Finset.sum_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hm i

/-- For D_i, index every reduced denominator, including the cap, by J. -/
def rowLCM (q : J → ℚ) : ℕ := Finset.univ.lcm fun j => (q j).den

theorem row_dvd (q : J → ℚ) (j : J) : (q j).den ∣ rowLCM q :=
  Finset.dvd_lcm (Finset.mem_univ j)

theorem row_pos (q : J → ℚ) : 0 < rowLCM q := by
  apply Nat.pos_of_ne_zero
  unfold rowLCM
  intro h
  obtain ⟨j,_,hj⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (q j).den_nz hj

def budgetLCM (P : ℚ) (d : ι → ℕ) (g : ι → ℚ) : ℕ :=
  Nat.lcm P.den (Finset.univ.lcm fun i => d i * (g i).den)

theorem budget_scale (P : ℚ) (hp : 0 ≤ P) (d : ι → ℕ) (g : ι → ℚ)
    (hd : ∀ i, 0 < d i) :
    0 < budgetLCM P d g ∧ NatScaled (budgetLCM P d g) (P : ℝ) ∧
    ∀ i, d i * (g i).den ∣ budgetLCM P d g := by
  unfold budgetLCM
  refine ⟨?_, clear_nonnegative P hp (Nat.dvd_lcm_left _ _), ?_⟩
  · apply Nat.lcm_pos P.den_pos
    apply Nat.pos_of_ne_zero
    intro h
    obtain ⟨i,_,hi⟩ := Finset.lcm_eq_zero_iff.mp h
    exact (Nat.mul_pos (hd i) (g i).den_pos).ne' hi
  · intro i
    have hi : d i * (g i).den ∣ Finset.univ.lcm (fun j => d j * (g j).den) :=
      Finset.dvd_lcm (f := fun j => d j * (g j).den) (Finset.mem_univ i)
    exact dvd_trans hi (Nat.dvd_lcm_right _ _)

end
end EDAB.Scales

#print axioms EDAB.Scales.Signed.widen
#print axioms EDAB.Scales.clear_rat
#print axioms EDAB.Scales.Signed.nat
#print axioms EDAB.Scales.clear_nonnegative
#print axioms EDAB.Scales.Signed.add
#print axioms EDAB.Scales.Signed.neg
#print axioms EDAB.Scales.Signed.min
#print axioms EDAB.Scales.Signed.max
#print axioms EDAB.Scales.Signed.abs
#print axioms EDAB.Scales.Signed.int_mul
#print axioms EDAB.Scales.clear_sum
#print axioms EDAB.Scales.affine
#print axioms EDAB.Scales.capped
#print axioms EDAB.Scales.near_scale
#print axioms EDAB.Scales.magnitude_scales
#print axioms EDAB.Scales.weighted
#print axioms EDAB.Scales.row_dvd
#print axioms EDAB.Scales.row_pos
#print axioms EDAB.Scales.budget_scale
