import Mathlib

/-! Exact robust rows, extension and the closed-loop comparison estimate.
The index type of a sum can be the subtype of off-diagonal indices. -/
namespace EDAB.Row
open Filter Topology
open scoped BigOperators

noncomputable section

def peak (a r x : ℝ) : ℝ := -a * x - r * |x|

def pick (a r l h : ℝ) : ℝ :=
  if r ≤ a then l else if a ≤ -r then h else max l (min 0 h)

theorem pick_mem {a r l h : ℝ} (lh : l ≤ h) :
    pick a r l h ∈ Set.Icc l h := by
  unfold pick
  split
  · exact ⟨le_rfl, lh⟩
  split
  · exact ⟨lh, le_rfl⟩
  exact ⟨le_max_left _ _, max_le lh (min_le_right _ _)⟩

private theorem abs_step {x y : ℝ} (xy : x ≤ y) : |x| - |y| ≤ y - x := by
  have t := abs_add_le (x - y) y
  rw [sub_add_cancel, abs_of_nonpos (sub_nonpos.mpr xy)] at t
  linarith

theorem pick_max {a r l h x : ℝ} (hr : 0 ≤ r) (xl : l ≤ x) (xh : x ≤ h) :
    peak a r x ≤ peak a r (pick a r l h) := by
  unfold pick
  split
  next ha =>
    unfold peak
    nlinarith only [mul_le_mul_of_nonneg_left (abs_step xl) hr,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr xl)]
  next ha =>
    split
    next hb =>
      have t := abs_add_le (h - x) x
      rw [sub_add_cancel, abs_of_nonneg (sub_nonneg.mpr xh)] at t
      have u : |h| - |x| ≤ h - x := by linarith
      unfold peak
      nlinarith only [mul_le_mul_of_nonneg_left u hr,
        mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr xh)]
    next hb =>
      have pa : 0 ≤ a + r := by linarith
      have ma : 0 ≤ r - a := by linarith
      by_cases sh : h ≤ 0
      · rw [min_eq_right sh, max_eq_right (xl.trans xh)]
        unfold peak
        rw [abs_of_nonpos sh, abs_of_nonpos (xh.trans sh)]
        nlinarith only [mul_nonneg ma (sub_nonneg.mpr xh)]
      · have zh : 0 ≤ h := by linarith
        rw [min_eq_left zh]
        by_cases sl : 0 ≤ l
        · rw [max_eq_left sl]
          unfold peak
          rw [abs_of_nonneg sl, abs_of_nonneg (sl.trans xl)]
          nlinarith only [mul_nonneg pa (sub_nonneg.mpr xl)]
        · rw [max_eq_right (le_of_not_ge sl)]
          unfold peak
          rw [abs_zero]
          rcases le_total x 0 with sx | sx
          · rw [abs_of_nonpos sx]
            nlinarith only [mul_nonpos_of_nonneg_of_nonpos ma sx]
          · rw [abs_of_nonneg sx]
            nlinarith only [mul_nonneg pa sx]

/-- Minimize the off-diagonal sum by independently selecting endpoints. -/
def lowEnd (a l h : ℝ) : ℝ := if 0 ≤ a then l else h
def highEnd (a l h : ℝ) : ℝ := if 0 ≤ a then h else l

theorem scalar_end {a l h x : ℝ} (xl : l ≤ x) (xh : x ≤ h) :
    lowEnd a l h ∈ Set.Icc l h ∧ highEnd a l h ∈ Set.Icc l h ∧
    a * lowEnd a l h = min (a*l) (a*h) ∧
    a * highEnd a l h = max (a*l) (a*h) ∧
    min (a*l) (a*h) ≤ a*x ∧ a*x ≤ max (a*l) (a*h) := by
  have lh := xl.trans xh
  by_cases ha : 0 ≤ a
  · have t := mul_le_mul_of_nonneg_left lh ha
    unfold lowEnd highEnd
    rw [if_pos ha, if_pos ha, min_eq_left t, max_eq_right t]
    exact ⟨⟨le_rfl,lh⟩, ⟨lh,le_rfl⟩, rfl, rfl, mul_le_mul_of_nonneg_left xl ha,
      mul_le_mul_of_nonneg_left xh ha⟩
  · have hz : a ≤ 0 := by linarith
    have t := mul_le_mul_of_nonpos_left lh hz
    unfold lowEnd highEnd
    rw [if_neg ha, if_neg ha, min_eq_right t, max_eq_left t]
    exact ⟨⟨lh,le_rfl⟩, ⟨le_rfl,lh⟩, rfl, rfl, mul_le_mul_of_nonpos_left xh hz,
      mul_le_mul_of_nonpos_left xl hz⟩

variable {ι : Type} [Fintype ι]

def inBox (L H X : ι → ℝ) : Prop := ∀ j, X j ∈ Set.Icc (L j) (H j)
def dotRow (A X : ι → ℝ) := ∑ j, A j * X j
def loSum (A L H : ι → ℝ) := ∑ j, min (A j * L j) (A j * H j)
def hiSum (A L H : ι → ℝ) := ∑ j, max (A j * L j) (A j * H j)

theorem off_diagonal (A L H : ι → ℝ) (lh : ∀ j, L j ≤ H j) :
    (∃ X, inBox L H X ∧ dotRow A X = loSum A L H) ∧
    (∃ X, inBox L H X ∧ dotRow A X = hiSum A L H) ∧
    ∀ X, inBox L H X → loSum A L H ≤ dotRow A X ∧ dotRow A X ≤ hiSum A L H := by
  have t := fun j => scalar_end (a := A j) (le_refl (L j)) (lh j)
  refine ⟨⟨fun j => lowEnd (A j) (L j) (H j), fun j => (t j).1, ?_⟩,
          ⟨fun j => highEnd (A j) (L j) (H j), fun j => (t j).2.1, ?_⟩, ?_⟩
  · exact Finset.sum_congr rfl fun j _ => (t j).2.2.1
  · exact Finset.sum_congr rfl fun j _ => (t j).2.2.2.1
  · intro X hX
    have k := fun j => (scalar_end (a := A j) (hX j).1 (hX j).2).2.2.2.2
    exact ⟨Finset.sum_le_sum (fun j _ => (k j).1), Finset.sum_le_sum (fun j _ => (k j).2)⟩

/-- Lemma 1. The upper endpoint uses the same extremizer with diagonal -a.
When the diagonal and decay vanish, either own-state endpoint gives zero. -/
theorem robust_row (A L H : ι → ℝ) {a r l h W b u η : ℝ}
    (lh : l ≤ h) (hLH : ∀ j, L j ≤ H j) (hr : 0 ≤ r) (hW : 0 ≤ W) (hb : 0 < b) :
    (∀ x ∈ Set.Icc l h, ∀ X, inBox L H X → ∀ w : ℝ, |w| ≤ W →
      |a*x + dotRow A X + b*u + w| ≤ r*|x| + η) ↔
    (peak a r (pick a r l h) - loSum A L H - η + W) / b ≤ u ∧
    u ≤ (-peak (-a) r (pick (-a) r l h) - hiSum A L H + η - W) / b := by
  obtain ⟨⟨P,hP,pval⟩,⟨Q,hQ,qval⟩,bounds⟩ := off_diagonal A L H hLH
  rw [div_le_iff₀ hb, le_div_iff₀ hb]
  constructor
  · intro good
    have m := (abs_le.mp (good _ (pick_mem (a := a) (r := r) lh) P hP (-W)
      (by rw [abs_neg, abs_of_nonneg hW]))).1
    have n := (abs_le.mp (good _ (pick_mem (a := -a) (r := r) lh) Q hQ W
      (by rw [abs_of_nonneg hW]))).2
    rw [pval] at m
    rw [qval] at n
    unfold peak
    constructor
    · nlinarith only [m]
    · nlinarith only [n]
  · rintro ⟨p,q⟩ x hx X hX w hw
    have m := pick_max (a := a) hr hx.1 hx.2
    have n := pick_max (a := -a) hr hx.1 hx.2
    unfold peak at m n p q
    exact abs_le.mpr ⟨by nlinarith only [p,m,(bounds X hX).1,(abs_le.mp hw).1],
      by nlinarith only [q,n,(bounds X hX).2,(abs_le.mp hw).2]⟩

def nearest (a c : ℤ) := max a (min 0 c)

theorem tick_iff {d U l h : ℝ} (hd : 0 < d) (m : ℤ) :
    (l ≤ d * m ∧ d * m ≤ h ∧ |d * m| ≤ U) ↔
    (max (-⌊U / d⌋) ⌈l / d⌉ ≤ m ∧ m ≤ min ⌊U / d⌋ ⌊h / d⌋) := by
  rw [max_le_iff, le_min_iff, neg_le, Int.le_floor, Int.ceil_le, Int.le_floor,
      Int.le_floor, Int.cast_neg, le_div_iff₀ hd, div_le_iff₀ hd, le_div_iff₀ hd,
      le_div_iff₀ hd, abs_le]
  constructor
  · rintro ⟨hl,hh,hn,hp⟩
    exact ⟨⟨by nlinarith only [hn], by nlinarith only [hl]⟩,
      by nlinarith only [hp], by nlinarith only [hh]⟩
  · rintro ⟨⟨hn,hl⟩,hp,hh⟩
    exact ⟨by nlinarith only [hl],by nlinarith only [hh],
      by nlinarith only [hn],by nlinarith only [hp]⟩

theorem nearest_tick {a c : ℤ} (h : a ≤ c) :
    a ≤ nearest a c ∧ nearest a c ≤ c ∧
    |nearest a c| = max 0 (max a (-c)) ∧
    ∀ m : ℤ, a ≤ m → m ≤ c → |nearest a c| ≤ |m| ∧
      (|nearest a c| = |m| → m = nearest a c) := by
  unfold nearest
  simp only [abs_eq_max_neg]
  refine ⟨by omega,by omega,by omega,?_⟩
  intro m hm hn
  exact ⟨by omega, by omega⟩

theorem minimum_cost (a c m : ι → ℤ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hm : ∀ i, a i ≤ m i ∧ m i ≤ c i) :
    (∑ i, w i * (↑|nearest (a i) (c i)| : ℝ)) ≤ ∑ i, w i * (↑|m i| : ℝ) := by
  refine Finset.sum_le_sum ?_
  intro i _
  have f := nearest_tick ((hm i).1.trans (hm i).2)
  have g := (f.2.2.2 (m i) (hm i).1 (hm i).2).1
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast g) (hw i).le

/-- Lemma 2 in integer endpoint coordinates, including zero and full width. -/
theorem extend_axis {M d l h : ℤ} (hl : -M ≤ l) (_lh : l ≤ h) (hh : h ≤ M)
    (hd : h - l ≤ d) (hdM : d ≤ 2*M) :
    ∃ t, -M ≤ t ∧ t ≤ l ∧ h ≤ t + d ∧ t + d ≤ M := by
  exact ⟨max (-M) (h-d), by omega, by omega, by omega, by omega⟩

omit [Fintype ι] in
theorem extend_box {M d l h : ι → ℤ}
    (axis : ∀ i, -M i ≤ l i ∧ l i ≤ h i ∧ h i ≤ M i ∧
      h i - l i ≤ d i ∧ d i ≤ 2*M i) :
    ∃ t : ι → ℤ, ∀ i, -M i ≤ t i ∧ t i ≤ l i ∧ h i ≤ t i + d i ∧
        t i + d i ≤ M i := by
  choose t ht using fun i => extend_axis (axis i).1 (axis i).2.1 (axis i).2.2.1
    (axis i).2.2.2.1 (axis i).2.2.2.2
  exact ⟨t,ht⟩

theorem maximal_suffices {I U : Type} (small large : I → Prop)
    (sub : I → I → Prop) (ok : I → U → Prop)
    (incl : ∀ i, large i → small i)
    (extend : ∀ i, small i → ∃ j, large j ∧ sub i j)
    (mono : ∀ i j u, sub i j → ok j u → ok i u) :
    (∀ i, small i → ∃ u, ok i u) ↔ (∀ j, large j → ∃ u, ok j u) := by
  refine ⟨fun h j hj => h j (incl j hj), ?_⟩
  intro h i hi
  obtain ⟨j,hj,hij⟩ := extend i hi
  obtain ⟨u,hu⟩ := h j hj
  exact ⟨u,mono i j u hij hu⟩

/-- Corollary 5 in units of the observation tick. -/
theorem coverage_axis {M d : ℤ} (hM : 1 ≤ M) :
    (∀ x : ℝ, -(M : ℝ) ≤ x → x ≤ M →
      ∃ l h : ℤ, -M ≤ l ∧ h ≤ M ∧ (l : ℝ) ≤ x ∧ x ≤ h ∧ h-l ≤ d) ↔ 1 ≤ d := by
  have pm : (1 : ℝ) ≤ M := by exact_mod_cast hM
  constructor
  · intro cover
    obtain ⟨l,h,_,_,hl,hh,hk⟩ := cover (1/2) (by linarith) (by linarith)
    have t : (2 : ℝ)*l ≤ 1 := by linarith
    have u : (1 : ℝ) ≤ 2*h := by linarith
    have lt : 2*l ≤ 1 := by exact_mod_cast t
    have ht : 1 ≤ 2*h := by exact_mod_cast u
    omega
  · intro hd x hx hy
    refine ⟨⌊x⌋,⌈x⌉,Int.le_floor.mpr ?_,Int.ceil_le.mpr hy,
      Int.floor_le x,Int.le_ceil x,?_⟩
    · simpa only [Int.cast_neg] using hx
    · have c : ⌈x⌉ ≤ ⌊x⌋ + 1 := by
        apply Int.ceil_le.mpr
        push_cast
        exact (Int.lt_floor_add_one x).le
      omega

theorem geometric_feedback {x : ℕ → ℝ} {r η X : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (res : η ≤ (1-r)*X)
    (start : |x 0| ≤ X) (t : ℕ)
    (step : ∀ n < t, |x (n+1)| ≤ r * |x n| + η) :
    |x t| ≤ X ∧ |x t| ≤ r^t * |x 0| + η * (1-r^t) / (1-r) := by
  induction t with
  | zero => simpa using start
  | succ n ih =>
    obtain ⟨bx,bg⟩ := ih (fun m hm => step m (by omega))
    have s := step n (by omega)
    constructor
    · nlinarith only [s, res, mul_le_mul_of_nonneg_left bx hr]
    · have hne : 1-r ≠ 0 := by linarith
      calc
        _ ≤ r * (r^n * |x 0| + η * (1-r^n) / (1-r)) + η :=
          s.trans (add_le_add (mul_le_mul_of_nonneg_left bg hr) le_rfl)
        _ = _ := by rw [pow_succ]; field_simp; ring

theorem envelope_limit {r η x₀ : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ => r^n * |x₀| + η * (1-r^n) / (1-r)) atTop
      (𝓝 (η / (1-r))) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa using ((h.mul_const |x₀|).add (((hc.sub h).const_mul η).div_const (1-r)))

theorem feedback_limsup {x : ℕ → ℝ} {r η X : ℝ}
    (hr : 0 ≤ r) (hr1 : r < 1) (res : η ≤ (1-r)*X)
    (start : |x 0| ≤ X) (step : ∀ n : ℕ, |x (n+1)| ≤ r * |x n| + η) :
    limsup (fun n => |x n|) atTop ≤ η / (1-r) := by
  have b := fun t => geometric_feedback hr hr1 res start t (fun n _ => step n)
  have hc : IsCoboundedUnder (· ≤ ·) atTop (fun n => |x n|) :=
    IsCoboundedUnder.of_frequently_ge (a := 0)
      (Eventually.of_forall (fun n => abs_nonneg (x n))).frequently
  have hb : IsBoundedUnder (· ≤ ·) atTop (fun n => |x n|) :=
    isBoundedUnder_of_eventually_le (a := X) (Eventually.of_forall (fun n => (b n).1))
  refine (limsup_le_iff hc hb).mpr ?_
  intro y hy
  have ht := (envelope_limit (η := η) (x₀ := x 0) hr hr1).eventually (gt_mem_nhds hy)
  exact ht.mono (fun n hn => lt_of_le_of_lt (b n).2 hn)

omit [Fintype ι] in
theorem coverage_box {M d : ι → ℤ} (hM : ∀ i, 1 ≤ M i) :
    (∀ x : ι → ℝ, (∀ i, -(M i : ℝ) ≤ x i ∧ x i ≤ M i) →
      ∃ l h : ι → ℤ, ∀ i, -M i ≤ l i ∧ h i ≤ M i ∧
        (l i : ℝ) ≤ x i ∧ x i ≤ h i ∧ h i - l i ≤ d i) ↔ ∀ i, 1 ≤ d i := by
  constructor
  · intro cover i
    have pm : ∀ j, (1 : ℝ) ≤ M j := by
      intro j
      exact_mod_cast hM j
    obtain ⟨l,h,H⟩ := cover (fun _ => 1/2)
      (fun j => ⟨by linarith only [pm j],by linarith only [pm j]⟩)
    obtain ⟨_,_,hl,hh,hk⟩ := H i
    have t : (2 : ℝ)*l i ≤ 1 := by linarith only [hl]
    have u : (1 : ℝ) ≤ 2*h i := by linarith only [hh]
    have lt : 2*l i ≤ 1 := by exact_mod_cast t
    have ht : 1 ≤ 2*h i := by exact_mod_cast u
    omega
  · intro hd x hx
    choose l h H using fun i => (coverage_axis (hM i)).mpr (hd i) (x i) (hx i).1 (hx i).2
    exact ⟨l,h,H⟩

theorem unique_minimum {a c m : ι → ℤ} {w : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hm : ∀ i, a i ≤ m i ∧ m i ≤ c i)
    (eq : (∑ i, w i * (↑|nearest (a i) (c i)| : ℝ)) = ∑ i, w i * (↑|m i| : ℝ)) :
    ∀ i, m i = nearest (a i) (c i) := by
  have g := fun i =>
    (nearest_tick ((hm i).1.trans (hm i).2)).2.2.2 (m i) (hm i).1 (hm i).2
  intro i
  by_contra ne
  have hi := lt_of_le_of_ne (g i).1 (fun e => ne ((g i).2 e))
  refine ne_of_lt ?_ eq
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (g j).1) (hw j).le
  · refine ⟨i,Finset.mem_univ _,?_⟩
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hi) (hw i)

theorem robust_ticks (A L H : ι → ℝ) {a r l h W b η d U : ℝ} (m : ℤ)
    (lh : l ≤ h) (hLH : ∀ j, L j ≤ H j) (hr : 0 ≤ r) (hW : 0 ≤ W)
    (hb : 0 < b) (hd : 0 < d) :
    let lo := (peak a r (pick a r l h) - loSum A L H - η + W) / b
    let hi := (-peak (-a) r (pick (-a) r l h) - hiSum A L H + η - W) / b
    ((∀ x ∈ Set.Icc l h, ∀ X, inBox L H X → ∀ w : ℝ, |w| ≤ W →
      |a*x + dotRow A X + b*(d*m) + w| ≤ r*|x| + η) ∧ |d*m| ≤ U) ↔
    (max (-⌊U / d⌋) ⌈lo / d⌉ ≤ m ∧ m ≤ min ⌊U / d⌋ ⌊hi / d⌋) := by
  dsimp only
  rw [robust_row A L H lh hLH hr hW hb, and_assoc, tick_iff hd m]

/-- Joint feasibility after conversion to integer rows. At any positive weights
the resource cap is met precisely when the nearest vector meets it. -/
theorem integer_admission {a c : ι → ℤ} {w : ι → ℝ} (P : ℝ)
    (hw : ∀ i, 0 < w i) :
    (∃ m : ι → ℤ, (∀ i, a i ≤ m i ∧ m i ≤ c i) ∧
       (∑ i, w i * (↑|m i| : ℝ)) ≤ P) ↔
    (∀ i, a i ≤ c i) ∧
       (∑ i, w i * (↑(max 0 (max (a i) (-c i))) : ℝ)) ≤ P := by
  constructor
  · rintro ⟨m,hm,hbudget⟩
    have hac := fun i => (hm i).1.trans (hm i).2
    refine ⟨hac,?_⟩
    have val := (minimum_cost a c m w hw hm).trans hbudget
    have ve := fun i => (nearest_tick (hac i)).2.2.1
    simpa only [ve] using val
  · rintro ⟨hac,hbudget⟩
    refine ⟨fun i => nearest (a i) (c i), fun i => ?_, ?_⟩
    · exact ⟨(nearest_tick (hac i)).1,(nearest_tick (hac i)).2.1⟩
    · have ve := fun i => (nearest_tick (hac i)).2.2.1
      simpa only [ve] using hbudget

end
end EDAB.Row

#print axioms EDAB.Row.pick_mem
#print axioms EDAB.Row.pick_max
#print axioms EDAB.Row.scalar_end
#print axioms EDAB.Row.off_diagonal
#print axioms EDAB.Row.robust_row
#print axioms EDAB.Row.tick_iff
#print axioms EDAB.Row.nearest_tick
#print axioms EDAB.Row.minimum_cost
#print axioms EDAB.Row.extend_axis
#print axioms EDAB.Row.extend_box
#print axioms EDAB.Row.maximal_suffices
#print axioms EDAB.Row.coverage_axis
#print axioms EDAB.Row.geometric_feedback
#print axioms EDAB.Row.envelope_limit
#print axioms EDAB.Row.feedback_limsup
#print axioms EDAB.Row.coverage_box
#print axioms EDAB.Row.unique_minimum
#print axioms EDAB.Row.robust_ticks
#print axioms EDAB.Row.integer_admission
