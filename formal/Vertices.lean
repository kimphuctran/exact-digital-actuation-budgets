import Mathlib

/-!
For each cell, work directly on integer positions x. A supporting affine
function only needs to be valid on x + T * t, i.e. inside the residue class.
Its slope selects a boundary representative in every coordinate. This gives
the discrete vertex theorem without extending the objective beyond a cell.
-/
noncomputable section
namespace EDAB.Vertices
open Finset
variable {ι κ : Type*} [Fintype ι]

def shift (x T t : ι → ℤ) : ι → ℤ := fun j => x j + T j * t j

def dot (a : ι → ℝ) (x : ι → ℤ) : ℝ := ∑ j, a j * (x j : ℝ)

def affine (b : ℝ) (a : ι → ℝ) (x : ι → ℤ) : ℝ := b + dot a x

/-- Lemma 3. The lifted intercept is at the chosen position x, with no
assumption that it is the least nonnegative representative. -/
theorem round_translate (b : ℝ) (a : ι → ℝ) (x T t k : ι → ℤ)
    (hk : ∀ j, a j * (T j : ℝ) = (k j : ℝ)) :
    ⌈affine b a (shift x T t)⌉ = ⌈affine b a x⌉ + ∑ j, k j * t j ∧
    ⌊affine b a (shift x T t)⌋ = ⌊affine b a x⌋ + ∑ j, k j * t j := by
  have he : affine b a (shift x T t) =
      affine b a x + ((∑ j, k j * t j : ℤ) : ℝ) := by
    unfold affine dot
    rw [add_assoc, Int.cast_sum, ← Finset.sum_add_distrib]
    apply congrArg (b + ·)
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [shift, Int.cast_add, Int.cast_mul, mul_add, ← mul_assoc, hk]
  rw [he, Int.ceil_add_intCast, Int.floor_add_intCast]
  exact ⟨rfl, rfl⟩

/-- A linear lower support on each coset of the period lattice. -/
def Supported (T : ι → ℤ) (f : (ι → ℤ) → ℝ) : Prop :=
  ∀ x, ∃ a : ι → ℝ, ∀ t, f x + dot a t ≤ f (shift x T t)

variable {T : ι → ℤ} {f g : (ι → ℤ) → ℝ}

theorem constSupport (T : ι → ℤ) (r : ℝ) : Supported T (fun _ => r) := by
  intro x
  exact ⟨fun _ => 0, fun t => by simp [dot]⟩

theorem addSupport (hf : Supported T f) (hg : Supported T g) :
    Supported T (fun x => f x + g x) := by
  intro x
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hg x
  refine ⟨fun j => a j + b j, ?_⟩
  intro t
  have hd : dot (fun j => a j + b j) t = dot a t + dot b t := by
    simp only [dot, add_mul, Finset.sum_add_distrib]
  rw [hd, add_add_add_comm]
  exact add_le_add (ha t) (hb t)

theorem maxSupport (hf : Supported T f) (hg : Supported T g) :
    Supported T (fun x => max (f x) (g x)) := by
  intro x
  rcases le_total (f x) (g x) with h | h
  · obtain ⟨a, ha⟩ := hg x
    refine ⟨a, fun t => ?_⟩
    change max (f x) (g x) + dot a t ≤ max (f (shift x T t)) (g (shift x T t))
    rw [max_eq_right h]
    exact (ha t).trans (le_max_right _ _)
  · obtain ⟨a, ha⟩ := hf x
    refine ⟨a, fun t => ?_⟩
    change max (f x) (g x) + dot a t ≤ max (f (shift x T t)) (g (shift x T t))
    rw [max_eq_left h]
    exact (ha t).trans (le_max_left _ _)

theorem mulSupport (hf : Supported T f) {r : ℝ} (hr : 0 ≤ r) :
    Supported T (fun x => r * f x) := by
  intro x
  obtain ⟨a, ha⟩ := hf x
  refine ⟨fun j => r * a j, fun t => ?_⟩
  have hd : dot (fun j => r * a j) t = r * dot a t := by
    simp only [dot, Finset.mul_sum, mul_assoc]
  rw [hd, ← mul_add]
  exact mul_le_mul_of_nonneg_left (ha t) hr

theorem sumSupport (s : Finset κ) (u : κ → (ι → ℤ) → ℝ)
    (h : ∀ i, Supported T (u i)) : Supported T (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using constSupport T 0
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact addSupport (h i) ih

theorem ceilSupport (b : ℝ) (a : ι → ℝ) (k : ι → ℤ)
    (hk : ∀ j, a j * (T j : ℝ) = (k j : ℝ)) :
    Supported T (fun x => (⌈affine b a x⌉ : ℝ)) := by
  intro x
  refine ⟨fun j => (k j : ℝ), fun t => ?_⟩
  change (⌈affine b a x⌉ : ℝ) + dot (fun j => (k j : ℝ)) t ≤ (⌈affine b a (shift x T t)⌉ : ℝ)
  rw [(round_translate b a x T t k hk).1]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, dot, le_refl]

theorem negFloorSupport (b : ℝ) (a : ι → ℝ) (k : ι → ℤ)
    (hk : ∀ j, a j * (T j : ℝ) = (k j : ℝ)) :
    Supported T (fun x => -(⌊affine b a x⌋ : ℝ)) := by
  intro x
  refine ⟨fun j => -(k j : ℝ), fun t => ?_⟩
  change -(⌊affine b a x⌋ : ℝ) + dot (fun j => -(k j : ℝ)) t ≤ -(⌊affine b a (shift x T t)⌋ : ℝ)
  rw [(round_translate b a x T t k hk).2]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, dot, neg_mul, Finset.sum_neg_distrib]
  exact le_of_eq (by ring)

def Band (p q d y : ℤ) : Prop :=
  p ≤ y ∧ y ≤ q ∧ (y < p + d ∨ q - d < y)

def Inside (l h x : ι → ℤ) : Prop := ∀ j, l j ≤ x j ∧ x j ≤ h j

def Candidate (l h T x : ι → ℤ) : Prop := ∀ j, Band (l j) (h j) (T j) (x j)

theorem move_to_band {p q d x : ℤ} (h : p ≤ x ∧ x ≤ q) (hd : 0 < d) (a : ℝ) :
    ∃ t : ℤ, Band p q d (x + d * t) ∧ 0 ≤ a * (t : ℝ) := by
  rcases le_total 0 a with ha | ha
  · have hn := Int.ediv_nonneg (sub_nonneg.mpr h.2) hd.le
    have hm := Int.emod_add_ediv (q - x) d
    have h₁ := Int.emod_nonneg (q - x) hd.ne'
    have h₂ := Int.emod_lt_of_pos (q - x) hd
    have h₃ := mul_nonneg hd.le hn
    refine ⟨(q - x) / d, ?_, mul_nonneg ha (by exact_mod_cast hn)⟩
    unfold Band
    omega
  · have hn := Int.ediv_nonneg (sub_nonneg.mpr h.1) hd.le
    have hm := Int.emod_add_ediv (x - p) d
    have h₁ := Int.emod_nonneg (x - p) hd.ne'
    have h₂ := Int.emod_lt_of_pos (x - p) hd
    have h₃ := mul_nonneg hd.le hn
    refine ⟨-((x - p) / d), ?_, mul_nonneg_of_nonpos_of_nonpos ha ?_⟩
    · unfold Band
      rw [mul_neg]
      omega
    · exact_mod_cast neg_nonpos.mpr hn

theorem band_test (l h : ι → ℤ) (hT : ∀ j, 0 < T j)
    (hf : Supported T f) (P : ℝ) :
    (∀ x, Inside l h x → f x ≤ P) ↔ (∀ x, Candidate l h T x → f x ≤ P) := by
  constructor
  · intro test x hx
    exact test x (fun j => ⟨(hx j).1, (hx j).2.1⟩)
  · intro test x hx
    obtain ⟨a, ha⟩ := hf x
    choose t ht hpos using fun j => move_to_band (hx j) (hT j) (a j)
    have hdot : 0 ≤ dot a t := Finset.sum_nonneg fun j _ => hpos j
    exact (le_add_of_nonneg_right hdot).trans ((ha t).trans (test _ ht))

/-- The lower endpoint and the negated upper endpoint are represented in
real coordinates only after taking the signed integer ceiling and floor.
The second branch uses -min(C,B) = max(-C,-B). -/
structure Rows (ι κ : Type*) where
  lo : κ → ℝ
  hi : κ → ℝ
  F : κ → ι → ℝ
  G : κ → ι → ℝ
  cap : κ → ℕ
  weight : κ → ℝ

variable (R : Rows ι κ)

def lower (i : κ) (x : ι → ℤ) : ℝ :=
  max (-(R.cap i : ℝ)) (⌈affine (R.lo i) (R.F i) x⌉ : ℝ)

def negUpper (i : κ) (x : ι → ℤ) : ℝ :=
  max (-(R.cap i : ℝ)) (-(⌊affine (R.hi i) (R.G i) x⌋ : ℝ))

def rowGap (i : κ) (x : ι → ℤ) : ℝ := lower R i x + negUpper R i x

variable [Fintype κ]

def cost (x : ι → ℤ) : ℝ :=
  ∑ i, R.weight i * max 0 (max (lower R i x) (negUpper R i x))

def passes (P : ℝ) (x : ι → ℤ) : Prop :=
  (∀ i, rowGap R i x ≤ 0) ∧ cost R x ≤ P

/-- Theorem 4, using any positive periods clearing the slopes. This is an
equivalence for every proposed budget, so it preserves the entire admissible
budget set, including the case of no finite threshold. -/
theorem exact_admission (l h : ι → ℤ) (P : ℝ) (hT : ∀ j, 0 < T j)
    (hw : ∀ i, 0 ≤ R.weight i)
    (hF : ∀ i, ∃ k : ι → ℤ, ∀ j, R.F i j * (T j : ℝ) = (k j : ℝ))
    (hG : ∀ i, ∃ k : ι → ℤ, ∀ j, R.G i j * (T j : ℝ) = (k j : ℝ)) :
    (∀ x, Inside l h x → passes R P x) ↔
      (∀ x, Candidate l h T x → passes R P x) := by
  have ha : ∀ i, Supported T (lower R i) := by
    intro i
    obtain ⟨k, hk⟩ := hF i
    exact maxSupport (constSupport T _) (ceilSupport (R.lo i) (R.F i) k hk)
  have hc : ∀ i, Supported T (negUpper R i) := by
    intro i
    obtain ⟨k, hk⟩ := hG i
    exact maxSupport (constSupport T _) (negFloorSupport (R.hi i) (R.G i) k hk)
  have hv : Supported T (cost R) := by
    unfold cost
    exact sumSupport Finset.univ
      (fun i x => R.weight i * max 0 (max (lower R i x) (negUpper R i x)))
      (fun i => mulSupport (maxSupport (constSupport T 0) (maxSupport (ha i) (hc i))) (hw i))
  constructor
  · intro test x hx
    exact test x (fun j => ⟨(hx j).1, (hx j).2.1⟩)
  · intro test x hx
    constructor
    · intro i
      have hs : Supported T (rowGap R i) := addSupport (ha i) (hc i)
      exact (band_test l h hT hs 0).2 (fun y hy => (test y hy).1 i) x hx
    · exact (band_test l h hT hv P).2 (fun y hy => (test y hy).2) x hx

/-- Equation (11) in the manuscript. -/
def period (F G : κ → ι → ℚ) (j : ι) : ℕ :=
  Finset.univ.lcm fun i => Nat.lcm (F i j).den (G i j).den

omit [Fintype ι] in
theorem period_pos (F G : κ → ι → ℚ) (j : ι) : 0 < period F G j := by
  by_contra hp
  have hh : period F G j = 0 := Nat.eq_zero_of_not_pos hp
  unfold period at hh
  obtain ⟨i, _, he⟩ := Finset.lcm_eq_zero_iff.mp hh
  exact (Nat.lcm_pos (Nat.pos_of_ne_zero (F i j).den_ne_zero)
    (Nat.pos_of_ne_zero (G i j).den_ne_zero)).ne' he

theorem clear_slope (r : ℚ) (d : ℕ) (hd : r.den ∣ d) :
    ∃ k : ℤ, (r : ℝ) * ((d : ℤ) : ℝ) = (k : ℝ) := by
  obtain ⟨m, rfl⟩ := hd
  refine ⟨r.num * (m : ℤ), ?_⟩
  have hp : (r.den : ℝ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  rw [Rat.cast_def]
  push_cast
  rw [← mul_assoc, div_mul_cancel₀ _ hp]

omit [Fintype ι] in
theorem period_clears (F G : κ → ι → ℚ) (i : κ) (j : ι) :
    (F i j).den ∣ period F G j ∧ (G i j).den ∣ period F G j := by
  have h : Nat.lcm (F i j).den (G i j).den ∣ period F G j :=
    Finset.dvd_lcm (s := Finset.univ) (f := fun u => Nat.lcm (F u j).den (G u j).den)
      (Finset.mem_univ i)
  exact ⟨(Nat.dvd_lcm_left _ _).trans h, (Nat.dvd_lcm_right _ _).trans h⟩

/-- Exact admission with the actual LCM periods of rational-affine rows. -/
theorem rational_admission (F G : κ → ι → ℚ) (l h : ι → ℤ) (P : ℝ)
    (hw : ∀ i, 0 ≤ R.weight i)
    (hf : ∀ i j, R.F i j = (F i j : ℝ))
    (hg : ∀ i j, R.G i j = (G i j : ℝ)) :
    (∀ x, Inside l h x → passes R P x) ↔
      (∀ x, Candidate l h (fun j => (period F G j : ℤ)) x → passes R P x) := by
  have hp : ∀ j, (0 : ℤ) < (period F G j : ℤ) := by
    intro j
    exact_mod_cast period_pos F G j
  refine exact_admission R l h P hp hw ?_ ?_
  · intro i
    choose k hk using fun j => clear_slope (F i j) _ (period_clears F G i j).1
    exact ⟨k, fun j => by rw [hf i j]; exact hk j⟩
  · intro i
    choose k hk using fun j => clear_slope (G i j) _ (period_clears F G i j).2
    exact ⟨k, fun j => by rw [hg i j]; exact hk j⟩

/-- Integer ticks before coercion, for the existential version of the test. -/
def tickLo (i : κ) (x : ι → ℤ) : ℤ :=
  max (-(R.cap i : ℤ)) ⌈affine (R.lo i) (R.F i) x⌉

def tickHi (i : κ) (x : ι → ℤ) : ℤ :=
  min (R.cap i : ℤ) ⌊affine (R.hi i) (R.G i) x⌋

def feasible (P : ℝ) (x : ι → ℤ) : Prop :=
  ∃ m : κ → ℤ, (∀ i, tickLo R i x ≤ m i ∧ m i ≤ tickHi R i x) ∧
    (∑ i, R.weight i * (↑|m i| : ℝ)) ≤ P

omit [Fintype κ] in
theorem lower_cast (i : κ) (x : ι → ℤ) :
    lower R i x = (tickLo R i x : ℝ) := by
  unfold lower tickLo
  rw [Int.cast_max, Int.cast_neg, Int.cast_natCast]

omit [Fintype κ] in
theorem upper_cast (i : κ) (x : ι → ℤ) :
    negUpper R i x = - (tickHi R i x : ℝ) := by
  unfold negUpper tickHi
  rw [Int.cast_min, Int.cast_natCast]
  rcases le_total (R.cap i : ℝ) (⌊affine (R.hi i) (R.G i) x⌋ : ℝ) with h | h
  · rw [min_eq_left h, max_eq_left (neg_le_neg h)]
  · rw [min_eq_right h, max_eq_right (neg_le_neg h)]

theorem passes_iff (P : ℝ) (x : ι → ℤ) (hw : ∀ i, 0 ≤ R.weight i) :
    passes R P x ↔ feasible R P x := by
  have rg : ∀ i, rowGap R i x ≤ 0 ↔ tickLo R i x ≤ tickHi R i x := by
    intro i
    rw [rowGap, lower_cast, upper_cast, ← sub_eq_add_neg, sub_nonpos, Int.cast_le]
  have mag (i : κ) :
      max 0 (max (lower R i x) (negUpper R i x)) =
      ((max 0 (max (tickLo R i x) (-(tickHi R i x))) : ℤ) : ℝ) := by
    rw [lower_cast, upper_cast]
    rw [Int.cast_max, Int.cast_max, Int.cast_zero, Int.cast_neg]
  constructor
  · rintro ⟨hg, hc⟩
    let m : κ → ℤ := fun i => max (tickLo R i x) (min 0 (tickHi R i x))
    refine ⟨m, ?_, le_trans ?_ hc⟩
    · intro i
      have hh := (rg i).1 (hg i)
      dsimp [m]
      omega
    · unfold cost
      refine Finset.sum_le_sum ?_
      intro i _
      rw [mag i]
      apply mul_le_mul_of_nonneg_left _ (hw i)
      rw [Int.cast_le]
      have hh := (rg i).1 (hg i)
      dsimp [m]
      rw [abs_eq_max_neg]
      omega
  · rintro ⟨m, hm, hc⟩
    refine ⟨fun i => (rg i).2 ((hm i).1.trans (hm i).2), le_trans ?_ hc⟩
    unfold cost
    refine Finset.sum_le_sum ?_
    intro i _
    rw [mag i]
    apply mul_le_mul_of_nonneg_left _ (hw i)
    rw [Int.cast_le, abs_eq_max_neg]
    have hh := hm i
    omega

theorem controller_iff (F G : κ → ι → ℚ) (l h : ι → ℤ) (P : ℝ)
    (hw : ∀ i, 0 ≤ R.weight i)
    (hf : ∀ i j, R.F i j = (F i j : ℝ))
    (hg : ∀ i j, R.G i j = (G i j : ℝ)) :
    (∀ x, Inside l h x → feasible R P x) ↔
      (∀ x, Candidate l h (fun j => (period F G j : ℤ)) x → passes R P x) := by
  have ha := rational_admission R F G l h P hw hf hg
  constructor
  · intro hm
    exact ha.1 (fun x hx => (passes_iff R P x hw).2 (hm x hx))
  · intro ht x hx
    exact (passes_iff R P x hw).1 (ha.2 ht x hx)

def reps (p q d : ℤ) : Finset ℤ :=
  Finset.Icc p (min q (p+d-1)) ∪ Finset.Icc (max p (q-d+1)) q

theorem mem_reps (p q d x : ℤ) : x ∈ reps p q d ↔ Band p q d x := by
  simp only [reps, Finset.mem_union, Finset.mem_Icc, Band, le_min_iff, max_le_iff]
  omega

theorem reps_card (p q d : ℤ) (hd : 0 < d) :
    (reps p q d).card = min (q+1-p).toNat (2*d).toNat := by
  by_cases h : q + 1 - p ≤ 2*d
  · have he : reps p q d = Finset.Icc p q := by
      ext x
      rw [mem_reps, Finset.mem_Icc]
      unfold Band
      omega
    rw [he, Int.card_Icc]
    omega
  · have he : reps p q d = Finset.Icc p (p+d-1) ∪ Finset.Icc (q-d+1) q := by
      unfold reps
      rw [min_eq_right (by omega), max_eq_right (by omega)]
    have hs : Disjoint (Finset.Icc p (p+d-1)) (Finset.Icc (q-d+1) q) := by
      refine Finset.disjoint_left.mpr ?_
      intro x hx hy
      rw [Finset.mem_Icc] at hx hy
      omega
    rw [he, Finset.card_union_of_disjoint hs, Int.card_Icc, Int.card_Icc]
    omega

variable [DecidableEq ι]

def candidates (l h T : ι → ℤ) : Finset (ι → ℤ) :=
  Fintype.piFinset (fun j => reps (l j) (h j) (T j))

theorem mem_candidates (l h T x : ι → ℤ) :
    x ∈ candidates l h T ↔ Candidate l h T x := by
  simp only [candidates, Fintype.mem_piFinset, mem_reps, Candidate]

theorem candidates_card (l h T : ι → ℤ) (hT : ∀ j, 0 < T j) :
    (candidates l h T).card = ∏ j, min (h j+1-l j).toNat (2*T j).toNat := by
  unfold candidates
  rw [Fintype.card_piFinset]
  exact Finset.prod_congr rfl fun j _ => reps_card _ _ _ (hT j)

theorem total_candidates_card {σ : Type*} (s : Finset σ) (l h D : σ → ι → ℤ)
    (hp : ∀ u, ∀ j, 0 < D u j)
    (sep : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → ∀ x, Inside (l u) (h u) x → ¬Inside (l v) (h v) x) :
    (s.biUnion fun u => candidates (l u) (h u) (D u)).card =
    ∑ u ∈ s, ∏ j, min (h u j+1-l u j).toNat (2*D u j).toNat := by
  classical
  have hs : s.toSet.PairwiseDisjoint (fun u => candidates (l u) (h u) (D u)) := by
    intro u hu v hv huv
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    have ax := (mem_candidates (l u) (h u) (D u) x).1 hx
    have ay := (mem_candidates (l v) (h v) (D v) x).1 hy
    exact sep u hu v hv huv x (fun j => ⟨(ax j).1, (ax j).2.1⟩)
      (fun j => ⟨(ay j).1, (ay j).2.1⟩)
  rw [Finset.card_biUnion hs]
  exact Finset.sum_congr rfl fun u _ => candidates_card _ _ _ (hp u)

/-- The three closed integer ranges implementing one coordinate split. -/
def signIndex (d x : ℤ) : Fin 3 := if x < -d then 0 else if x < 0 then 1 else 2

def axisLo (l d : ℤ) (s : Fin 3) : ℤ :=
  if s = 0 then l else if s = 1 then max l (-d) else max l 0

def axisHi (h d : ℤ) (s : Fin 3) : ℤ :=
  if s = 0 then min h (-d-1) else if s = 1 then min h (-1) else h

theorem axis_iff (l h d x : ℤ) (s : Fin 3) (hd : 0 ≤ d) :
    (axisLo l d s ≤ x ∧ x ≤ axisHi h d s) ↔
    (l ≤ x ∧ x ≤ h) ∧ signIndex d x = s := by
  fin_cases s <;> simp [axisLo, axisHi, signIndex, le_min_iff, max_le_iff]
  all_goals try split_ifs
  all_goals omega

def signOf (d x : ι → ℤ) : ι → Fin 3 := fun j => signIndex (d j) (x j)

def cellLo (l d : ι → ℤ) (s : ι → Fin 3) := fun j => axisLo (l j) (d j) (s j)
def cellHi (h d : ι → ℤ) (s : ι → Fin 3) := fun j => axisHi (h j) (d j) (s j)

omit [Fintype ι] [DecidableEq ι] in
theorem cell_iff (l h d x : ι → ℤ) (s : ι → Fin 3) (hd : ∀ j, 0 ≤ d j) :
    Inside (cellLo l d s) (cellHi h d s) x ↔ Inside l h x ∧ signOf d x = s := by
  constructor
  · intro hx
    have hj := fun j => (axis_iff (l j) (h j) (d j) (x j) (s j) (hd j)).1 (hx j)
    exact ⟨fun j => (hj j).1, funext fun j => (hj j).2⟩
  · rintro ⟨hx, he⟩ j
    exact (axis_iff (l j) (h j) (d j) (x j) (s j) (hd j)).2
      ⟨hx j, congrFun he j⟩

theorem cell_count (S : Finset (ι → Fin 3)) :
    S.card ≤ 3 ^ Fintype.card ι := by
  simpa only [Fintype.card_fun, Fintype.card_fin] using S.card_le_univ

omit [DecidableEq ι] in
/-- All sign cells, indexed by the left endpoint. Empty cells have no
points. F and G are the rational slopes of the two uncapped bounds. -/
theorem all_cells_iff (rs : (ι → Fin 3) → Rows ι κ)
    (F G : (ι → Fin 3) → κ → ι → ℚ) (l h d : ι → ℤ) (P : ℝ)
    (hd : ∀ j, 0 ≤ d j)
    (hw : ∀ s i, 0 ≤ (rs s).weight i)
    (hf : ∀ s i j, (rs s).F i j = (F s i j : ℝ))
    (hg : ∀ s i j, (rs s).G i j = (G s i j : ℝ)) :
    (∀ x, Inside l h x → feasible (rs (signOf d x)) P x) ↔
    (∀ s x, Candidate (cellLo l d s) (cellHi h d s)
      (fun j => (period (F s) (G s) j : ℤ)) x → passes (rs s) P x) := by
  have hh := fun s => controller_iff (rs s) (F s) (G s) (cellLo l d s) (cellHi h d s)
    P (hw s) (hf s) (hg s)
  constructor
  · intro test s
    apply (hh s).1
    intro x hx
    obtain ⟨hi, hs⟩ := (cell_iff l h d x s hd).1 hx
    have a := test x hi
    rw [hs] at a
    exact a
  · intro test x hx
    exact (hh (signOf d x)).2 (test _) x
      ((cell_iff l h d x (signOf d x) hd).2 ⟨hx, rfl⟩)

theorem sign_cells_card (S : Finset (ι → Fin 3)) (l h d : ι → ℤ)
    (D : (ι → Fin 3) → ι → ℤ) (hd : ∀ j, 0 ≤ d j) (hp : ∀ s j, 0 < D s j) :
    (S.biUnion fun s => candidates (cellLo l d s) (cellHi h d s) (D s)).card =
    ∑ s ∈ S, ∏ j, min (cellHi h d s j + 1 - cellLo l d s j).toNat (2*D s j).toNat := by
  refine total_candidates_card S (cellLo l d) (cellHi h d) D hp ?_
  intro u _ v _ hne x hu hv
  exact hne (((cell_iff l h d x u hd).1 hu).2.symm.trans
    ((cell_iff l h d x v hd).1 hv).2)

end EDAB.Vertices

#print axioms EDAB.Vertices.round_translate
#print axioms EDAB.Vertices.constSupport
#print axioms EDAB.Vertices.addSupport
#print axioms EDAB.Vertices.maxSupport
#print axioms EDAB.Vertices.mulSupport
#print axioms EDAB.Vertices.sumSupport
#print axioms EDAB.Vertices.ceilSupport
#print axioms EDAB.Vertices.negFloorSupport
#print axioms EDAB.Vertices.move_to_band
#print axioms EDAB.Vertices.band_test
#print axioms EDAB.Vertices.exact_admission
#print axioms EDAB.Vertices.period_pos
#print axioms EDAB.Vertices.clear_slope
#print axioms EDAB.Vertices.period_clears
#print axioms EDAB.Vertices.rational_admission
#print axioms EDAB.Vertices.lower_cast
#print axioms EDAB.Vertices.upper_cast
#print axioms EDAB.Vertices.passes_iff
#print axioms EDAB.Vertices.controller_iff
#print axioms EDAB.Vertices.mem_reps
#print axioms EDAB.Vertices.reps_card
#print axioms EDAB.Vertices.mem_candidates
#print axioms EDAB.Vertices.candidates_card
#print axioms EDAB.Vertices.total_candidates_card
#print axioms EDAB.Vertices.axis_iff
#print axioms EDAB.Vertices.cell_iff
#print axioms EDAB.Vertices.cell_count
#print axioms EDAB.Vertices.all_cells_iff
#print axioms EDAB.Vertices.sign_cells_card
