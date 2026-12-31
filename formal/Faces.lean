import Mathlib
/-!
We use integer coordinates translated by the lower corner in each sign cell.
Affine equality tests include row collapse and exhaustion of a shared budget.
-/
namespace EDAB.Faces
open Finset
noncomputable section

def Binary (x : ℝ) : Prop := ∃ k : ℕ, ∃ z : ℤ, x * 2^k = z

theorem binary_zero : Binary 0 := ⟨0, 0, by simp⟩

theorem binary_add {x y : ℝ} (hx : Binary x) (hy : Binary y) : Binary (x+y) := by
  obtain ⟨k, a, ha⟩ := hx
  obtain ⟨l, b, hb⟩ := hy
  refine ⟨k+l, a * 2^l + b * 2^k, ?_⟩
  push_cast
  rw [pow_add, ← ha, ← hb]
  ring

theorem binary_neg {x : ℝ} (hx : Binary x) : Binary (-x) := by
  obtain ⟨k, a, ha⟩ := hx
  exact ⟨k, -a, by rw [neg_mul, ha, Int.cast_neg]⟩

theorem binary_mul {x : ℝ} (hx : Binary x) (n : ℕ) : Binary (x * n) := by
  obtain ⟨k, a, ha⟩ := hx
  refine ⟨k, a * (n : ℤ), ?_⟩
  push_cast
  rw [← ha]
  ring

theorem binary_sum {ι : Type} (s : Finset ι) (u : ι → ℝ)
    (hu : ∀ i, Binary (u i)) : Binary (∑ i ∈ s, u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using binary_zero
  | @insert j S hj ih =>
    rw [Finset.sum_insert hj]
    exact binary_add (hu j) ih

structure Form (ι : Type) where
  offset : ℝ
  slope : ι → ℝ

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def val (f : Form ι) (x : ι → ℕ) : ℝ := f.offset + ∑ i, f.slope i * (x i : ℝ)
def box (d x : ι → ℕ) : Prop := ∀ i, x i ≤ d i

def sample (d : ι → ℕ) (u : ι → Bool) (j : Option ι) (i : ι) : ℕ :=
  if j = some i then
    (if u i then d i - 1 else min 1 (d i))
  else if u i then d i else 0

omit [Fintype ι] in
theorem sample_in (d : ι → ℕ) (u : ι → Bool) (j : Option ι) :
    box d (sample d u j) := by
  intro i
  unfold sample
  split_ifs <;> omega

def samples (d : ι → ℕ) : Finset (ι → ℕ) :=
  Finset.univ.image (fun z : (ι → Bool) × Option ι => sample d z.1 z.2)

theorem sample_count (d : ι → ℕ) :
    (samples d).card ≤ (Fintype.card ι + 1) * 2 ^ Fintype.card ι := by
  unfold samples
  refine (Finset.card_image_le).trans ?_
  simp [Fintype.card_fun, Nat.mul_comm]

theorem total_count {σ : Type} (s : Finset σ) (d : σ → ι → ℕ)
    (h : s.card ≤ 3 ^ Fintype.card ι) :
    (∑ c ∈ s, (samples (d c)).card) ≤
      (Fintype.card ι + 1) * 6 ^ Fintype.card ι := by
  let n := Fintype.card ι
  calc
    _ ≤ ∑ _c ∈ s, (n + 1) * 2 ^ n := sum_le_sum fun c _ => sample_count (d c)
    _ = s.card * ((n + 1) * 2 ^ n) := by simp
    _ ≤ 3 ^ n * ((n + 1) * 2 ^ n) := Nat.mul_le_mul_right _ h
    _ = (n + 1) * 6 ^ n := by rw [← mul_assoc, mul_comm (3^n), mul_assoc, ← mul_pow]; norm_num

def signs (f : Form ι) (i : ι) : Bool := decide (0 < f.slope i)

omit [Fintype ι] in
theorem corner_dom (d : ι → ℕ) (f : Form ι) (x : ι → ℕ) (hx : box d x) (i : ι) :
    f.slope i * (x i : ℝ) ≤ f.slope i * (sample d (signs f) none i : ℝ) := by
  by_cases h : 0 < f.slope i
  · simpa [sample, signs, h] using mul_le_mul_of_nonneg_left
      (show (x i : ℝ) ≤ d i by exact_mod_cast hx i) h.le
  · simpa [sample, signs, h] using
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Nat.cast_nonneg (α := ℝ) (x i))

def check (f g : Form ι) (x : ι → ℕ) : Prop :=
  val f x ≤ 0 ∧ (val f x = 0 → Binary (val g x))

theorem face_iff (d : ι → ℕ) (f g : Form ι) :
    (∀ x, box d x → check f g x) ↔ (∀ u j, check f g (sample d u j)) := by
  constructor
  · exact fun h u j => h _ (sample_in d u j)
  intro h x hx
  let u := signs f
  let b := sample d u none
  have hb : check f g b := h u none
  have dom : ∀ i, f.slope i * (x i : ℝ) ≤ f.slope i * (b i : ℝ) :=
    corner_dom d f x hx
  have le : val f x ≤ val f b := by
    unfold val
    exact add_le_add le_rfl (sum_le_sum fun i _ => dom i)
  refine ⟨le.trans hb.1, ?_⟩
  intro hzero
  have bz : val f b = 0 := le_antisymm hb.1 (hzero ▸ le : 0 ≤ val f b)
  have bin := hb.2 bz
  have term : ∀ i, f.slope i * (x i : ℝ) = f.slope i * (b i : ℝ) := by
    intro i
    by_contra hi
    have lt : val f x < val f b := by
      unfold val
      have aux := sum_lt_sum (s := (univ : Finset ι)) (fun j _ => dom j) ⟨i, mem_univ i, lt_of_le_of_ne (dom i) hi⟩
      linarith
    exact (ne_of_lt lt) (hzero.trans bz.symm)
  have diff : ∀ i, Binary (g.slope i * ((x i : ℝ) - (b i : ℝ))) := by
    intro i
    by_cases same : x i = b i
    · simpa [same] using binary_zero
    have z : f.slope i = 0 := by
      by_contra nz
      exact same (by exact_mod_cast (mul_left_cancel₀ nz (term i)))
    have bi : b i = 0 := by simp [b, u, signs, sample, z]
    have di : 1 ≤ d i := by have hi := hx i; omega
    let y := sample d u (some i)
    have step : ∀ q : Form ι, val q y = val q b + q.slope i := by
      intro q
      have inc : ∀ j, q.slope j * (y j : ℝ) =
          q.slope j * (b j : ℝ) + (if i = j then q.slope i else 0) := by
        intro j
        by_cases ij : i = j
        · subst j
          simp [bi, y, u, signs, sample, z, min_eq_left di]
        · simp [y, b, sample, ij]
      unfold val
      simp_rw [inc]
      simp [Finset.sum_add_distrib, add_assoc]
    have yz : val f y = 0 := by rw [step, z, bz, add_zero]
    have yg : Binary (val g y) := (h u (some i)).2 yz
    have coeff := binary_add yg (binary_neg bin)
    rw [step g, add_right_comm, add_neg_cancel, zero_add] at coeff
    simpa [bi] using binary_mul coeff (x i)
  have all := binary_add bin (binary_sum univ _ diff)
  have formula : val g b + (∑ i, g.slope i * ((x i : ℝ) - (b i : ℝ))) = val g x := by
    simp only [val, mul_sub, sum_sub_distrib]
    ring
  rwa [formula] at all

variable {κ : Type} [Fintype κ]

def gap (a b : Form ι) : Form ι :=
  ⟨a.offset - b.offset, fun j => a.slope j - b.slope j⟩

omit [DecidableEq ι] in
theorem val_gap (a b : Form ι) (x : ι → ℕ) :
    val (gap a b) x = val a x - val b x := by
  simp only [val, gap, sub_mul, sum_sub_distrib]
  ring

def excess (u : κ → Form ι) (w : κ → ℝ) (P : ℝ) : Form ι :=
  ⟨(∑ i, w i * (u i).offset) - P, fun j => ∑ i, w i * (u i).slope j⟩

omit [DecidableEq ι] in
theorem val_excess (u : κ → Form ι) (w : κ → ℝ) (P : ℝ) (x : ι → ℕ) :
    val (excess u w P) x = (∑ i, w i * val (u i) x) - P := by
  simp only [val, excess, Finset.sum_mul, mul_add, Finset.mul_sum, sum_add_distrib, mul_assoc]
  rw [Finset.sum_comm]
  ring

/-- Two lower and two upper branches per row. The three magnitude branches
are 0, the uncapped lower endpoint, and the negative upper endpoint. -/
structure Cell (ι κ : Type) where
  lower : κ → Bool → Form ι
  upper : κ → Bool → Form ι
  mag : κ → Fin 3 → Form ι
  weight : κ → ℝ
  budget : ℝ

variable (R : Cell ι κ)
def selected (s : κ → Fin 3) : κ → Form ι := fun i => R.mag i (s i)

def conditions (x : ι → ℕ) : Prop :=
  (∀ i a b, val (R.lower i a) x ≤ val (R.upper i b) x ∧
    (val (R.lower i a) x = val (R.upper i b) x → Binary (val (R.lower i a) x))) ∧
  (∀ s : κ → Fin 3, (∑ i, R.weight i * val (selected R s i) x) ≤ R.budget ∧
    ((∑ i, R.weight i * val (selected R s i) x) = R.budget →
      ∀ i, Binary (val (selected R s i) x)))

theorem theorem11 [Nonempty κ] (d : ι → ℕ) :
    (∀ x, box d x → conditions R x) ↔
      (∀ u j, conditions R (sample d u j)) := by
  constructor
  · exact fun h u j => h _ (sample_in d u j)
  intro h x hx
  constructor
  · intro i a b
    have t := (face_iff d (gap (R.lower i a) (R.upper i b)) (R.lower i a)).2
    simp only [check, val_gap, sub_nonpos, sub_eq_zero] at t
    exact t (fun u j => (h u j).1 i a b) x hx
  · intro s
    have each (i : κ) := (face_iff d (excess (selected R s) R.weight R.budget)
      (selected R s i)).2
    simp only [check, val_excess, sub_nonpos, sub_eq_zero] at each
    have test (i : κ) := each i (fun u j =>
      ⟨((h u j).2 s).1, fun eq => ((h u j).2 s).2 eq i⟩) x hx
    obtain ⟨i⟩ := ‹Nonempty κ›
    exact ⟨(test i).1, fun eq k => (test k).2 eq⟩

omit [DecidableEq ι] in
theorem active_cost (x : ι → ℕ) (hw : ∀ i, 0 < R.weight i)
    (m : κ → ℝ) (dominates : ∀ i j, val (R.mag i j) x ≤ m i)
    (attains : ∀ i, ∃ j, val (R.mag i j) x = m i) :
    (∀ s : κ → Fin 3, (∑ i, R.weight i * val (selected R s i) x) ≤ R.budget ∧
      ((∑ i, R.weight i * val (selected R s i) x) = R.budget →
        ∀ i, Binary (val (selected R s i) x))) ↔
    (∑ i, R.weight i * m i) ≤ R.budget ∧
      ((∑ i, R.weight i * m i) = R.budget → ∀ i, Binary (m i)) := by
  constructor
  · intro h
    choose s hs using attains
    simpa only [selected, hs] using h s
  · rintro ⟨le,tight⟩ s
    have he (i : κ) : val (selected R s i) x ≤ m i := dominates i (s i)
    have hmul := fun i => mul_le_mul_of_nonneg_left (he i) (hw i).le
    have hs := sum_le_sum (s := (univ : Finset κ)) fun i _ => hmul i
    refine ⟨hs.trans le, ?_⟩
    intro eq i
    have eq' := le_antisymm le (eq.ge.trans hs)
    have hi : val (selected R s i) x = m i := by
      by_contra hn
      have hlt := sum_lt_sum (s := (univ : Finset κ)) (fun k _ => hmul k)
        ⟨i, mem_univ i, mul_lt_mul_of_pos_left (lt_of_le_of_ne (he i) hn) (hw i)⟩
      exact (ne_of_lt hlt) (eq.trans eq'.symm)
    rw [hi]
    exact tight eq' i


/-- Relate branchwise equalities to a single capped row. The displayed
lower and upper bounds are attained and dominate their other branches. -/
theorem row_pair (L U : Bool → ℝ) (a b : ℝ)
    (ld : ∀ i, L i ≤ a) (ud : ∀ j, b ≤ U j)
    (la : ∃ i, L i = a) (ua : ∃ j, U j = b) :
    (∀ i j, L i ≤ U j ∧ (L i = U j → Binary (L i))) ↔
      (a ≤ b ∧ (a = b → Binary a)) := by
  constructor
  · intro h
    obtain ⟨i, rfl⟩ := la
    obtain ⟨j, rfl⟩ := ua
    exact h i j
  · rintro ⟨le,tight⟩ i j
    refine ⟨(ld i).trans (le.trans (ud j)), ?_⟩
    intro eq
    have same := le_antisymm (ld i) (le.trans ((ud j).trans eq.ge))
    rw [same]
    exact tight (le_antisymm le ((ud j).trans (eq.ge.trans (ld i))))

omit [DecidableEq ι] in
theorem capped_condition (x : ι → ℕ) (hw : ∀ i, 0 < R.weight i)
    (a b m : κ → ℝ)
    (ld : ∀ i j, val (R.lower i j) x ≤ a i)
    (ud : ∀ i j, b i ≤ val (R.upper i j) x)
    (la : ∀ i, ∃ j, val (R.lower i j) x = a i)
    (ua : ∀ i, ∃ j, val (R.upper i j) x = b i)
    (md : ∀ i j, val (R.mag i j) x ≤ m i)
    (ma : ∀ i, ∃ j, val (R.mag i j) x = m i) :
    conditions R x ↔
    (∀ i, a i ≤ b i ∧ (a i = b i → Binary (a i))) ∧
    (∑ i, R.weight i * m i) ≤ R.budget ∧
      ((∑ i, R.weight i * m i) = R.budget → ∀ i, Binary (m i)) := by
  unfold conditions
  refine and_congr ?_ (active_cost R x hw m md ma)
  exact forall_congr' (fun i => row_pair (fun j => val (R.lower i j) x)
    (fun j => val (R.upper i j) x) _ _ (ld i) (ud i) (la i) (ua i))

end
end EDAB.Faces

#print axioms EDAB.Faces.binary_zero
#print axioms EDAB.Faces.binary_add
#print axioms EDAB.Faces.binary_neg
#print axioms EDAB.Faces.binary_mul
#print axioms EDAB.Faces.binary_sum
#print axioms EDAB.Faces.sample_in
#print axioms EDAB.Faces.sample_count
#print axioms EDAB.Faces.total_count
#print axioms EDAB.Faces.corner_dom
#print axioms EDAB.Faces.face_iff
#print axioms EDAB.Faces.val_gap
#print axioms EDAB.Faces.val_excess
#print axioms EDAB.Faces.theorem11
#print axioms EDAB.Faces.active_cost
#print axioms EDAB.Faces.row_pair
#print axioms EDAB.Faces.capped_condition
