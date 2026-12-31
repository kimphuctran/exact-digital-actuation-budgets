import Mathlib

/-! Exact scalar witnesses for the numbered counterexamples.
    The integer inequalities below clear only positive denominators. -/
namespace EDAB.Examples

-- Example 6: |x/5 + m| ≤ 1/5 under the input cap of two ticks.
def accepts (x m : ℤ) : Prop :=
  -1 ≤ x + 5*m ∧ x + 5*m ≤ 1 ∧ -2 ≤ m ∧ m ≤ 2

theorem example6 :
    accepts (-5) 1 ∧ accepts (-1) 0 ∧ accepts 0 0 ∧ accepts 5 (-1) ∧
    ¬ ∃ m : ℤ, accepts (-2) m := by
  refine ⟨by norm_num [accepts], by norm_num [accepts], by norm_num [accepts],
    by norm_num [accepts], ?_⟩
  rintro ⟨m, hm⟩
  unfold accepts at hm
  omega

theorem noThird (k : ℕ) : ¬ (3 : ℤ) ∣ (2 : ℤ)^k := by
  intro h
  have hn : (3 : ℕ) ∣ (2 : ℕ)^k := by exact_mod_cast h
  have hp : Nat.Prime 3 := by decide
  have hh : (3 : ℕ) ∣ 2 := hp.dvd_of_dvd_pow hn
  norm_num at hh

-- At x = 1 the real interval is [-1,-1/3].  A budget of 1/3 forces -1/3.
theorem example10 (u : ℝ) :
    (|2/3 + u| ≤ 1/3 ∧ |u| ≤ 1/3 ↔ u = -1/3) ∧
    (u = -1/3 → ¬ ∃ (k : ℕ) (z : ℤ), u * 2^k = z) ∧
    |(2:ℝ)/3 - 1/2| ≤ 1/3 := by
  refine ⟨?_, ?_, by rw [abs_le]; norm_num⟩
  · rw [abs_le, abs_le]
    constructor
    · rintro ⟨⟨_, h⟩, hl, _⟩
      linarith
    · intro he
      subst u
      norm_num
  · rintro rfl ⟨k, z, hz⟩
    have eq : (2 : ℝ)^k = 3 * (-(z : ℝ)) := by linarith
    exact noThird k ⟨-z, by exact_mod_cast eq⟩

-- Example 12: the endpoint inequalities force a singleton on every width-five box.
def forced (l : ℚ) : ℚ := -l/3 - 5/6

theorem example12_singleton (l u : ℚ) :
    (-5/6 ≤ l/3 + u ∧ (l+5)/3 + u ≤ 5/6) ↔ u = forced l := by
  unfold forced
  constructor
  · rintro ⟨h, g⟩
    linarith
  · intro h
    constructor <;> linarith

theorem example12 :
    forced (-4) = 1/2 ∧ forced (-3) = 1/6 ∧ forced (-2) = -1/6 ∧
    forced (-1) = -1/2 ∧
    ¬ ∃ (k : ℕ) (z : ℤ), forced (-3) * 2^k = z := by
  refine ⟨by norm_num [forced], by norm_num [forced], by norm_num [forced],
    by norm_num [forced], ?_⟩
  rintro ⟨k, z, hz⟩
  rw [show forced (-3) = 1/6 by norm_num [forced]] at hz
  have eq : (2 : ℚ)^k = 3 * (2 * (z : ℚ)) := by linarith
  exact noThird k ⟨2*z, by exact_mod_cast eq⟩

-- Example 15.  m and n are absolute ticks. Each magnitude lies in [1/7,1].
def admitted (i j m n : ℕ) : Prop :=
  2^i ≤ 7*m ∧ m ≤ 2^i ∧ 2^j ≤ 7*n ∧ n ≤ 2^j ∧
  7*(m*2^j + n*2^i) ≤ 3*2^i*2^j

theorem example15_unique (i j : ℕ) (hi : i ≤ 2) (hj : j ≤ 5) :
    (∃ m n, admitted i j m n) ↔ i = 2 ∧ j = 5 := by
  constructor
  · rintro ⟨m, n, h⟩
    unfold admitted at h
    interval_cases i <;> interval_cases j <;> norm_num at h ⊢ <;> omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨1, 5, by norm_num [admitted]⟩

theorem example15_cost :
    admitted 4 4 3 3 ∧ 4 + 5*4 < 2 + 5*5 ∧
    (1:ℚ)/4 + 3/16 > 3/7 ∧ (1:ℚ)/4 + 5/32 ≤ 3/7 := by
  norm_num [admitted]

theorem half_step_erosion :
    -(2:ℚ)/25 ≤ -1/16 ∧ -(1:ℚ)/16 ≤ -1/50 ∧
    ¬ ∃ x : ℚ, -2/25 + 1/32 ≤ x ∧ x ≤ -1/50 - 1/32 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rintro ⟨x, hl, hu⟩
  linarith

end EDAB.Examples

#print axioms EDAB.Examples.example6
#print axioms EDAB.Examples.noThird
#print axioms EDAB.Examples.example10
#print axioms EDAB.Examples.example12_singleton
#print axioms EDAB.Examples.example12
#print axioms EDAB.Examples.example15_unique
#print axioms EDAB.Examples.example15_cost
#print axioms EDAB.Examples.half_step_erosion
