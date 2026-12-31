import Mathlib

/-!
Prescribed-grid rounding and unrestricted dyadic admission.
The index B denotes maximal boxes.  We represent a capped signed interval
by the interval of attainable absolute magnitudes.  This change of variable
is exact (magnitude_iff).  Scale certificates are the integer products
obtained after clearing the common denominators in the paper.
-/
namespace EDAB.Cutoff

noncomputable section

def near (l r : ℝ) : ℝ := max 0 (max l (-r))
def far (l r : ℝ) : ℝ := if l ≤ r then max (-l) r else -1

theorem magnitude_iff (l r t : ℝ) :
    (near l r ≤ t ∧ t ≤ far l r) ↔
      ∃ u : ℝ, l ≤ u ∧ u ≤ r ∧ |u| = t := by
  unfold near far
  rw [max_le_iff, max_le_iff]
  constructor
  · rintro ⟨⟨ht, hl, hr⟩, h⟩
    split at h
    · rcases le_max_iff.mp h with a | a
      · exact ⟨-t, by linarith, by linarith, by rw [abs_neg, abs_of_nonneg ht]⟩
      · exact ⟨t, hl, a, abs_of_nonneg ht⟩
    · linarith
  · rintro ⟨u, hl, hr, rfl⟩
    rw [if_pos (hl.trans hr)]
    refine ⟨⟨abs_nonneg _, hl.trans (le_abs_self _), (neg_le_neg hr).trans
      (neg_le_abs _)⟩, ?_⟩
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h]
      exact hr.trans (le_max_right _ _)
    · rw [abs_of_nonpos h]
      exact (neg_le_neg hl).trans (le_max_left _ _)

def Scaled (D : ℕ) (x : ℝ) : Prop := ∃ m : ℕ, x * (D : ℝ) = (m : ℝ)
def Grid (k : ℕ) (x : ℝ) : Prop := ∃ m : ℕ, x * 2^k = (m : ℝ)
def Dyadic (x : ℝ) : Prop := ∃ k : ℕ, Grid k x

theorem grid_nested {j k : ℕ} {x : ℝ} (h : j ≤ k) (hx : Grid j x) :
    Grid k x := by
  obtain ⟨m, hm⟩ := hx
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨m * 2^d, ?_⟩
  rw [pow_add, ← mul_assoc, hm]
  push_cast
  rfl

theorem scaled_gap {D : ℕ} {x y : ℝ} (hx : Scaled D x)
    (hy : Scaled D y) (hd : 0 < D) (h : x < y) :
    x * D + 1 ≤ y * D := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  have hh := mul_lt_mul_of_pos_right h (show (0:ℝ) < D by exact_mod_cast hd)
  rw [ha, hb] at hh ⊢
  have ab : a < b := by exact_mod_cast hh
  exact_mod_cast (show a + 1 ≤ b by omega)

theorem forced_grid {x : ℝ} {D K : ℕ} (hD : 0 < D) (h : D ≤ 2^K)
    (hx : Scaled D x) (hd : Dyadic x) : Grid K x := by
  classical
  unfold Dyadic at hd
  let k := Nat.find hd
  have hk : Grid k x := Nat.find_spec hd
  obtain ⟨m, hm⟩ := hk
  suffices hh : k ≤ K from grid_nested hh ⟨m, hm⟩
  by_contra hb
  have oddm : ¬ 2 ∣ m := by
    rintro ⟨a, ha⟩
    have gg : Grid (k-1) x := by
      refine ⟨a, ?_⟩
      have hh := hm
      conv_lhs at hh => rw [show k = k-1+1 by omega, pow_succ]
      rw [ha] at hh
      push_cast at hh
      linarith
    have hh : k ≤ k-1 := Nat.find_min' hd gg
    omega
  obtain ⟨a, ha⟩ := hx
  have hh : (D : ℝ) * m = (2 : ℝ)^k * a := by
    rw [← hm, ← ha]
    ring
  have dd : D * m = 2^k * a := by exact_mod_cast hh
  have cp : Nat.Coprime (2^k) m :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr oddm).pow_left k
  have dv : 2^k ∣ D := cp.dvd_of_dvd_mul_right ⟨a, dd⟩
  have hkD := Nat.le_of_dvd hD dv
  have hlt : (2 : ℕ)^K < 2^k := pow_lt_pow_right₀ (by norm_num) (by omega)
  omega

variable {ι B : Type} [Fintype ι]
def cost (w x : ι → ℝ) : ℝ := ∑ i, w i * x i
def RealOK (a b : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) : Prop :=
  ∀ t, (∀ i, a t i ≤ b t i) ∧ cost w (a t) ≤ P
def Fits (a b : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) (k : ι → ℕ) : Prop :=
  ∀ t, ∃ x : ι → ℝ, (∀ i, a t i ≤ x i ∧ x i ≤ b t i ∧ Grid (k i) (x i)) ∧
    cost w x ≤ P
def Criteria (a b : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) : Prop :=
  RealOK a b w P ∧ (∀ t i, a t i = b t i → Dyadic (a t i)) ∧
    (∀ t, cost w (a t) = P → ∀ i, Dyadic (a t i))

variable {a b : B → ι → ℝ} {w : ι → ℝ} {P : ℝ} {k j : ι → ℕ}

theorem cost_mono {x y : ι → ℝ} (hw : ∀ i, 0 < w i) (h : ∀ i, x i ≤ y i) :
    cost w x ≤ cost w y :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i).le

theorem prop7_rounding [Nonempty ι] {x y d : ι → ℝ} (hw : ∀ i, 0 < w i)
    (h : ∀ i, x i ≤ y i ∧ y i < x i + d i) :
    0 ≤ cost w y - cost w x ∧ cost w y - cost w x < cost w d := by
  refine ⟨sub_nonneg.mpr (cost_mono hw fun i => (h i).1), ?_⟩
  unfold cost
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  rw [← mul_sub]
  exact mul_lt_mul_of_pos_left (by linarith [(h i).2]) (hw i)

theorem prop8_nested (h : ∀ i, j i ≤ k i) (f : Fits a b w P j) : Fits a b w P k := by
  intro t
  obtain ⟨x, hx, hc⟩ := f t
  exact ⟨x, fun i => ⟨(hx i).1, (hx i).2.1, grid_nested (h i) (hx i).2.2⟩, hc⟩

theorem necessary (hw : ∀ i, 0 < w i) (f : Fits a b w P k) :
    Criteria a b w P := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    obtain ⟨x, hx, hc⟩ := f t
    exact ⟨fun i => (hx i).1.trans (hx i).2.1,
      (cost_mono hw fun i => (hx i).1).trans hc⟩
  · intro t i he
    obtain ⟨x, hx, _⟩ := f t
    have hh : a t i = x i := le_antisymm (hx i).1 ((hx i).2.1.trans he.ge)
    rw [hh]
    exact ⟨k i, (hx i).2.2⟩
  · intro t he i
    obtain ⟨x, hx, hc⟩ := f t
    have eq : a t i = x i := by
      by_contra hn
      have hlt : cost w (a t) < cost w x := by
        unfold cost
        apply Finset.sum_lt_sum
        · intro z _
          exact mul_le_mul_of_nonneg_left (hx z).1 (hw z).le
        · exact ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left
            (lt_of_le_of_ne (hx i).1 hn) (hw i)⟩
      linarith
    rw [eq]
    exact ⟨k i, (hx i).2.2⟩

def up (K : ℕ) (z : ℝ) : ℝ := (⌈z * 2^K⌉₊ : ℝ) / 2^K

theorem up_bounds (K : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    z ≤ up K z ∧ up K z < z + 1 / 2^K ∧ Grid K (up K z) := by
  have hp : (0 : ℝ) < 2^K := by positivity
  unfold up
  refine ⟨(le_div_iff₀ hp).mpr (Nat.le_ceil _), (div_lt_iff₀ hp).mpr ?_,
    ⟨⌈z * 2^K⌉₊, div_mul_cancel₀ _ hp.ne'⟩⟩
  rw [add_mul, div_mul_cancel₀ _ hp.ne']
  exact Nat.ceil_lt_add_one (mul_nonneg hz hp.le)

theorem up_le {K : ℕ} {x y : ℝ} (hxy : x ≤ y) (hy : Grid K y) : up K x ≤ y := by
  obtain ⟨m, hm⟩ := hy
  apply (div_le_iff₀ (show (0 : ℝ) < 2^K by positivity)).mpr
  rw [hm]
  apply Nat.cast_le.mpr
  apply Nat.ceil_le.mpr
  rw [← hm]
  exact mul_le_mul_of_nonneg_right hxy (by positivity)

structure Endpoints (a b : B → ι → ℝ) (D : ι → ℕ) : Prop where
  positive : ∀ i, 0 < D i
  nonneg : ∀ t i, 0 ≤ a t i
  scaled : ∀ t i, a t i ≤ b t i → Scaled (D i) (a t i) ∧ Scaled (D i) (b t i)

variable {D : ι → ℕ} {H K : ℕ}

omit [Fintype ι] in
theorem can_round (ed : Endpoints a b D) (big : ∀ i, D i ≤ 2^K)
    (ab : ∀ t i, a t i ≤ b t i)
    (single : ∀ t i, a t i = b t i → Dyadic (a t i))
    (t : B) (i : ι) : up K (a t i) ≤ b t i := by
  obtain ⟨hl, hr⟩ := ed.scaled t i (ab t i)
  rcases (ab t i).eq_or_lt with he | hlt
  · have g := forced_grid (ed.positive i) (big i) hl (single t i he)
    exact (up_le le_rfl g).trans he.le
  · have da := scaled_gap hl hr (ed.positive i) hlt
    have dd : (D i : ℝ) ≤ 2^K := by exact_mod_cast big i
    have hp : (0 : ℝ) < 2^K := by positivity
    have step : 1 / (2 : ℝ)^K ≤ b t i - a t i := by
      apply (div_le_iff₀ hp).mpr
      exact (show 1 ≤ (b t i - a t i) * (D i : ℝ) by linarith).trans
        (mul_le_mul_of_nonneg_left dd (sub_nonneg.mpr hlt.le))
    linarith [(up_bounds K (ed.nonneg t i)).2.1]

variable [Nonempty ι]

theorem round_cost (hw : ∀ i, 0 < w i) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i)
    (N : ℕ) :
    cost w (fun i => up N (z i)) - cost w z < (∑ i, w i) / 2^N := by
  have hh := (prop7_rounding (x := z) (y := fun i => up N (z i))
    (d := fun _ => 1 / 2^N) hw
    (fun i => ⟨(up_bounds N (hz i)).1, (up_bounds N (hz i)).2.1⟩)).2
  unfold cost at hh ⊢
  rw [← Finset.sum_mul, mul_one_div] at hh
  exact hh

theorem sufficient (ed : Endpoints a b D) (hw : ∀ i, 0 < w i)
    (big : ∀ i, D i ≤ 2^K) (hp : 0 < H)
    (sp : Scaled H P) (sc : ∀ t, Scaled H (cost w (a t)))
    (budgetBound : (H : ℝ) * (∑ i, w i) ≤ 2^K)
    (ok : Criteria a b w P) : Fits a b w P (fun _ => K) := by
  intro t
  have ab := fun t => (ok.1 t).1
  rcases (ok.1 t).2.eq_or_lt with he | hlt
  · refine ⟨a t, ?_, he.le⟩
    intro i
    exact ⟨le_rfl, ab t i, forced_grid (ed.positive i) (big i)
      (ed.scaled t i (ab t i)).1 (ok.2.2 t he i)⟩
  · refine ⟨(fun i => up K (a t i)), ?_, ?_⟩
    · exact fun i => ⟨(up_bounds K (ed.nonneg t i)).1, can_round ed big ab ok.2.1 t i,
        (up_bounds K (ed.nonneg t i)).2.2⟩
    · have hpos : (0 : ℝ) < H := by exact_mod_cast hp
      have sep := scaled_gap (sc t) sp hp hlt
      have s : 1 / (H : ℝ) ≤ P - cost w (a t) :=
        (div_le_iff₀ hpos).mpr (by linarith)
      have h : (∑ i, w i) / 2^K ≤ 1 / (H : ℝ) :=
        (div_le_div_iff₀ (by positivity) hpos).mpr (by linarith)
      linarith [round_cost hw (ed.nonneg t) K]

theorem theorem9 (ed : Endpoints a b D) (hw : ∀ i, 0 < w i)
    (big : ∀ i, D i ≤ 2^K) (hp : 0 < H)
    (sp : Scaled H P) (sc : ∀ t, Scaled H (cost w (a t)))
    (budgetBound : (H : ℝ) * (∑ i, w i) ≤ 2^K) :
    ((∃ k, Fits a b w P k) ↔ Fits a b w P (fun _ => K)) ∧
    (Fits a b w P (fun _ => K) ↔ Criteria a b w P) := by
  have suff := sufficient ed hw big hp sp sc budgetBound
  refine ⟨⟨?_, fun f => ⟨_, f⟩⟩, ⟨necessary hw, suff⟩⟩
  rintro ⟨k, f⟩
  exact suff (necessary hw f)

omit [Nonempty ι] in
theorem no_dyadic_singleton (hw : ∀ i, 0 < w i) {t : B} {i : ι}
    (eq : a t i = b t i) (bad : ¬ Dyadic (a t i)) :
    ¬ ∃ p k, Fits a b w p k := by
  rintro ⟨p, k, f⟩
  exact bad ((necessary hw f).2.1 t i eq)

theorem approximate (ed : Endpoints a b D) (hw : ∀ i, 0 < w i)
    (realOK : RealOK a b w P)
    (single : ∀ t i, a t i = b t i → Dyadic (a t i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, Fits a b w (P + ε) (fun _ => n) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt
    (max (∑ i, (D i : ℝ)) ((∑ i, w i) / ε)) (show (1:ℝ) < 2 by norm_num)
  have bd : ∀ i, D i ≤ 2^n := by
    intro i
    have ht : (D i : ℝ) ≤ ∑ j, (D j : ℝ) :=
      Finset.single_le_sum (f := fun j => (D j : ℝ)) (fun _ _ => by positivity)
        (Finset.mem_univ i)
    have hh : (D i : ℝ) ≤ 2^n := ht.trans ((le_max_left _ _).trans hn.le)
    exact_mod_cast hh
  have gap : (∑ i, w i) / 2^n < ε := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have hw' := (div_lt_iff₀ he).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    linarith
  refine ⟨n, ?_⟩
  intro t
  refine ⟨fun i => up n (a t i), ?_, ?_⟩
  · intro i
    exact ⟨(up_bounds n (ed.nonneg t i)).1,
      can_round ed bd (fun u => (realOK u).1) single t i, (up_bounds n (ed.nonneg t i)).2.2⟩
  · linarith [(realOK t).2, round_cost hw (ed.nonneg t) n]

theorem corollary13 (ed : Endpoints a b D) (hw : ∀ i, 0 < w i)
    (realOK : RealOK a b w P) (least : ∀ q, RealOK a b w q → P ≤ q)
    (single : ∀ t i, a t i = b t i → Dyadic (a t i))
    (big : ∀ i, D i ≤ 2^K) (hp : 0 < H)
    (sp : Scaled H P) (sc : ∀ t, Scaled H (cost w (a t)))
    (budgetBound : (H : ℝ) * (∑ i, w i) ≤ 2^K) :
    IsGLB {p : ℝ | ∃ k, Fits a b w p k} P ∧
    ((∃ k, Fits a b w P k) ↔ ∀ t, cost w (a t) = P → ∀ i, Dyadic (a t i)) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro p ⟨k, f⟩
    exact least p (necessary hw f).1
  · intro q low
    by_contra ht
    have lt : P < q := lt_of_not_ge ht
    obtain ⟨n, f⟩ := approximate ed hw realOK single (show 0 < (q-P)/2 by linarith)
    have hq : q ≤ P + (q-P)/2 := low (show P + (q-P)/2 ∈
      {p : ℝ | ∃ k, Fits a b w p k} from ⟨_, f⟩)
    linarith
  · rintro ⟨k, f⟩
    exact (necessary hw f).2.2
  · intro tight
    exact ⟨_, sufficient ed hw big hp sp sc budgetBound ⟨realOK, single, tight⟩⟩

/- General, not necessarily binary, command spacing (Propositions 7 and 8). -/
def OnStep (δ y : ℝ) : Prop := ∃ m : ℕ, y = m * δ

def stepUp (δ x : ℝ) : ℝ := (⌈x / δ⌉₊ : ℝ) * δ

theorem stepUp_spec {x δ : ℝ} (hx : 0 ≤ x) (hδ : 0 < δ) :
    x ≤ stepUp δ x ∧ stepUp δ x < x + δ ∧ OnStep δ (stepUp δ x) ∧
    ∀ z, x ≤ z → OnStep δ z → stepUp δ x ≤ z := by
  refine ⟨(div_le_iff₀ hδ).mp (Nat.le_ceil (x / δ)), ?_, ⟨⌈x / δ⌉₊, rfl⟩, ?_⟩
  · have hh := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hδ.le)) hδ
    rw [add_mul, div_mul_cancel₀ _ hδ.ne', one_mul] at hh
    exact hh
  · rintro z hz ⟨m, rfl⟩
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.ceil_le.mpr ((div_le_iff₀ hδ).mpr hz))) hδ.le

def AtSteps (a b : B → ι → ℝ) (w d : ι → ℝ) (P : ℝ) : Prop :=
  ∀ t, ∃ y : ι → ℝ, (∀ i, a t i ≤ y i ∧ y i ≤ b t i ∧ OnStep (d i) (y i)) ∧
    cost w y ≤ P

variable {d e : ι → ℝ}

omit [Nonempty ι] in
theorem prop8 (h : ∀ i, ∃ m : ℕ, d i = m * e i) (f : AtSteps a b w d P) :
    AtSteps a b w e P := by
  intro t
  obtain ⟨x, hx, hc⟩ := f t
  refine ⟨x, ?_, hc⟩
  intro i
  obtain ⟨m, hm⟩ := h i
  obtain ⟨n, hn⟩ := (hx i).2.2
  refine ⟨(hx i).1, (hx i).2.1, n*m, ?_⟩
  rw [hn, hm, Nat.cast_mul, mul_assoc]

theorem prop7 [Fintype B] [Nonempty B]
    (hw : ∀ i, 0 < w i) (hd : ∀ i, 0 < d i) (ha : ∀ t i, 0 ≤ a t i)
    (existsTick : ∀ t i, ∃ z, a t i ≤ z ∧ z ≤ b t i ∧ OnStep (d i) z)
    (hP : IsGreatest (Set.range (fun t => cost w (a t))) P) :
    ∃ Q : ℝ, IsLeast {q | AtSteps a b w d q} Q ∧
      0 ≤ Q - P ∧ Q - P < cost w d := by
  let y (t : B) (i : ι) := stepUp (d i) (a t i)
  have ys := fun t i => stepUp_spec (ha t i) (hd i)
  obtain ⟨u, _, hu⟩ := Finset.exists_max_image (Finset.univ : Finset B)
    (fun t => cost w (y t)) Finset.univ_nonempty
  have top : ∀ t, cost w (y t) ≤ cost w (y u) := fun t => hu t (Finset.mem_univ _)
  have err : ∀ t, 0 ≤ cost w (y t) - cost w (a t) ∧
      cost w (y t) - cost w (a t) < cost w d :=
    fun t => prop7_rounding hw fun i => ⟨(ys t i).1, (ys t i).2.1⟩
  refine ⟨cost w (y u), ⟨?_, ?_⟩, ?_, ?_⟩
  · intro t
    refine ⟨y t, ?_, top t⟩
    intro i
    obtain ⟨z, hz, hb, hs⟩ := existsTick t i
    exact ⟨(ys t i).1, ((ys t i).2.2.2 z hz hs).trans hb, (ys t i).2.2.1⟩
  · intro q hq
    change AtSteps a b w d q at hq
    obtain ⟨z, hz, hc⟩ := hq u
    exact (cost_mono hw (x := y u) (y := z)
      (fun i => (ys u i).2.2.2 _ (hz i).1 (hz i).2.2)).trans hc
  · obtain ⟨t, ht⟩ := hP.1
    change cost w (a t) = P at ht
    linarith [(err t).1, top t]
  · have h : cost w (a u) ≤ P := hP.2 ⟨u, rfl⟩
    linarith [(err u).2]

theorem prop7_fine [Fintype B] [Nonempty B]
    (hw : ∀ i, 0 < w i) (ha : ∀ t i, 0 ≤ a t i)
    (width : ∀ t i, a t i < b t i)
    (hP : IsGreatest (Set.range (fun t => cost w (a t))) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ d : ι → ℝ, (∀ i, 0 < d i ∧ d i < δ) →
      ∃ Q : ℝ, IsLeast {q | AtSteps a b w d q} Q ∧ 0 ≤ Q - P ∧ Q - P < ε := by
  let widthAt (p : B × ι) := b p.1 p.2 - a p.1 p.2
  obtain ⟨p, _, hm⟩ := Finset.exists_min_image (Finset.univ : Finset (B × ι))
    widthAt Finset.univ_nonempty
  have hsum : 0 < ∑ i, w i :=
    Finset.sum_pos (fun i _ => hw i) Finset.univ_nonempty
  have pos : 0 < widthAt p := sub_pos.mpr (width p.1 p.2)
  refine ⟨min (widthAt p) (ε / ∑ i, w i), lt_min pos (div_pos hε hsum), ?_⟩
  intro d hd
  have ticks : ∀ t i, ∃ z, a t i ≤ z ∧ z ≤ b t i ∧ OnStep (d i) z := by
    intro t i
    have small : d i < b t i - a t i :=
      (((lt_min_iff.mp (hd i).2).1).trans_le (hm (t, i) (Finset.mem_univ _)))
    have sr := stepUp_spec (ha t i) (hd i).1
    exact ⟨_, sr.1, by linarith [sr.2.1], sr.2.2.1⟩
  obtain ⟨Q, hQ, h0, hlt⟩ := prop7 hw (fun i => (hd i).1) ha ticks hP
  refine ⟨Q, hQ, h0, hlt.trans ?_⟩
  calc
    cost w d < ∑ i, w i * (ε / ∑ j, w j) := by
      unfold cost
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro i _
      exact mul_lt_mul_of_pos_left (lt_min_iff.mp (hd i).2).2 (hw i)
    _ = ε := by rw [← Finset.sum_mul, mul_comm, div_mul_cancel₀ _ hsum.ne']

/- A common multiple of the endpoint and weight products clears the cost. -/
omit [Nonempty ι] in
theorem clear_cost {x : ι → ℝ} {g : ι → ℕ} (hx : ∀ i, Scaled (D i) (x i))
    (hw : ∀ i, Scaled (g i) (w i)) (dvd : ∀ i, D i * g i ∣ H) :
    Scaled H (cost w x) := by
  have term : ∀ i, ∃ m : ℕ, w i * x i * H = (m : ℝ) := by
    intro i
    obtain ⟨n, hn⟩ := hx i
    obtain ⟨m, hm⟩ := hw i
    obtain ⟨c, hc⟩ := dvd i
    refine ⟨m * n * c, ?_⟩
    rw [hc]
    push_cast
    rw [← hm, ← hn]
    ring
  choose m hm using term
  refine ⟨∑ i, m i, ?_⟩
  unfold cost
  rw [Finset.sum_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => hm i

omit [Nonempty ι] in
theorem finite_cutoff (D : ι → ℕ) (H : ℕ) (w : ι → ℝ) :
    ∃ K : ℕ, (∀ i, D i ≤ 2^K) ∧ (H : ℝ) * (∑ i, w i) ≤ 2^K := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt
    (max (∑ i, (D i : ℝ)) ((H : ℝ) * ∑ i, w i)) (show (1:ℝ) < 2 by norm_num)
  refine ⟨k, ?_, (le_max_right _ _).trans hk.le⟩
  intro i
  have ht : (D i : ℝ) ≤ ∑ j, (D j : ℝ) :=
    Finset.single_le_sum (f := fun j => (D j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  have hh : (D i : ℝ) ≤ 2^k := ht.trans ((le_max_left _ _).trans hk.le)
  exact_mod_cast hh

theorem theorem9_from_denominators {g : ι → ℕ}
    (ed : Endpoints a b D) (hw : ∀ i, 0 < w i)
    (sw : ∀ i, Scaled (g i) (w i)) (dvd : ∀ i, D i * g i ∣ H)
    (big : ∀ i, D i ≤ 2^K) (hp : 0 < H) (sp : Scaled H P)
    (budgetBound : (H : ℝ) * (∑ i, w i) ≤ 2^K) :
    ((∃ k, Fits a b w P k) ↔ Fits a b w P (fun _ => K)) ∧
    (Fits a b w P (fun _ => K) ↔ Criteria a b w P) := by
  have suff : Criteria a b w P → Fits a b w P (fun _ => K) := by
    intro ok
    have sc : ∀ t, Scaled H (cost w (a t)) := by
      intro t
      exact clear_cost (fun i => (ed.scaled t i ((ok.1 t).1 i)).1) sw dvd
    exact sufficient ed hw big hp sp sc budgetBound ok
  refine ⟨⟨?_, fun f => ⟨_, f⟩⟩, ⟨necessary hw, suff⟩⟩
  rintro ⟨k, f⟩
  exact suff (necessary hw f)

theorem real_abs_integer (z : ℤ) : |(z : ℝ)| = (z.natAbs : ℝ) := by
  rw [Nat.cast_natAbs]
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (show (0:ℝ) ≤ z by exact_mod_cast h)]
  · rw [abs_of_nonpos h, abs_of_nonpos (show (z:ℝ) ≤ 0 by exact_mod_cast h), Int.cast_neg]

theorem signed_grid (x : ℝ) (N : ℕ) :
    Grid N |x| ↔ ∃ z : ℤ, x * 2^N = (z : ℝ) := by
  constructor
  · rintro ⟨m, hm⟩
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hm
      exact ⟨m, by simpa using hm⟩
    · rw [abs_of_nonpos h] at hm
      refine ⟨-(m : ℤ), ?_⟩
      push_cast
      linarith
  · rintro ⟨z, hz⟩
    refine ⟨z.natAbs, ?_⟩
    rw [← abs_of_nonneg (show (0:ℝ) ≤ 2^N by positivity), ← abs_mul, hz]
    exact real_abs_integer z

/- Relating the transformed criteria to signed real commands. -/
theorem near_far_eq_iff {l r : ℝ} (h : l ≤ r) :
    near l r = far l r ↔ l = r := by
  unfold near far
  rw [if_pos h]
  simp only [max_def]
  split_ifs <;> constructor <;> intro he <;> linarith

theorem near_far_lt_iff (l r : ℝ) :
    near l r < far l r ↔ l < r := by
  unfold near far
  simp only [max_def]
  split_ifs <;> constructor <;> intro he <;> linarith

theorem near_abs {l r : ℝ} (h : l ≤ r) :
    near l r = |max l (min 0 r)| := by
  unfold near
  simp only [abs_eq_max_neg, min_def, max_def]
  split_ifs <;> linarith

theorem magnitude_nonneg (l r : ℝ) : 0 ≤ near l r := le_max_left _ _

theorem signed_step {δ : ℝ} (hd : 0 < δ) (x : ℝ) :
    OnStep δ |x| ↔ ∃ m : ℤ, x = m * δ := by
  constructor
  · rintro ⟨m, hm⟩
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h] at hm
      exact ⟨m, by simpa using hm⟩
    · rw [abs_of_nonpos h] at hm
      refine ⟨-(m : ℤ), ?_⟩
      push_cast
      linarith
  · rintro ⟨z, rfl⟩
    refine ⟨z.natAbs, ?_⟩
    rw [abs_mul, abs_of_pos hd, real_abs_integer]

def FitsVia (l r : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) (G : ι → ℝ → Prop) : Prop :=
  ∀ t, ∃ u : ι → ℝ, (∀ i, l t i ≤ u i ∧ u i ≤ r t i ∧ G i (u i)) ∧
    cost w (fun i => |u i|) ≤ P

omit [Nonempty ι] in
theorem map_signed (l r : B → ι → ℝ) (w : ι → ℝ) (P : ℝ)
    (F G : ι → ℝ → Prop) (equiv : ∀ i x, F i |x| ↔ G i x) :
    (∀ t, ∃ y : ι → ℝ, (∀ i, near (l t i) (r t i) ≤ y i ∧
      y i ≤ far (l t i) (r t i) ∧ F i (y i)) ∧ cost w y ≤ P) ↔
      FitsVia l r w P G := by
  constructor
  · intro h t
    obtain ⟨y, hy, hc⟩ := h t
    have choices : ∀ i, ∃ u : ℝ, l t i ≤ u ∧ u ≤ r t i ∧ |u| = y i :=
      fun i => (magnitude_iff _ _ _).mp ⟨(hy i).1, (hy i).2.1⟩
    choose u hu using choices
    refine ⟨u, ?_, ?_⟩
    · intro i
      refine ⟨(hu i).1, (hu i).2.1, (equiv i (u i)).mp ?_⟩
      rw [(hu i).2.2]
      exact (hy i).2.2
    · have eq : (fun i => |u i|) = y := funext (fun i => (hu i).2.2)
      rw [eq]
      exact hc
  · intro h t
    obtain ⟨u, hu, hc⟩ := h t
    refine ⟨fun i => |u i|, ?_, hc⟩
    intro i
    have hh := (magnitude_iff (l t i) (r t i) |u i|).mpr ⟨u i, (hu i).1, (hu i).2.1, rfl⟩
    exact ⟨hh.1, hh.2, (equiv i _).mpr (hu i).2.2⟩

omit [Nonempty ι] in
theorem signed_fits (l r : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) (k : ι → ℕ) :
    Fits (fun t i => near (l t i) (r t i)) (fun t i => far (l t i) (r t i)) w P k ↔
      FitsVia l r w P (fun i x => ∃ z : ℤ, x * 2^(k i) = (z : ℝ)) :=
  map_signed l r w P (fun i => Grid (k i)) (fun i x => ∃ z : ℤ, x * 2^(k i) = (z : ℝ))
    (fun i x => signed_grid x (k i))

omit [Nonempty ι] in
theorem signed_atSteps (l r : B → ι → ℝ) (w : ι → ℝ) (P : ℝ) (hd : ∀ i, 0 < d i) :
    AtSteps (fun t i => near (l t i) (r t i)) (fun t i => far (l t i) (r t i)) w d P ↔
      FitsVia l r w P (fun i x => ∃ z : ℤ, x = (z : ℝ) * d i) :=
  map_signed l r w P (fun i => OnStep (d i)) (fun i x => ∃ z : ℤ, x = (z : ℝ) * d i)
    (fun i x => signed_step (hd i) x)

end
end EDAB.Cutoff

#print axioms EDAB.Cutoff.magnitude_iff
#print axioms EDAB.Cutoff.grid_nested
#print axioms EDAB.Cutoff.scaled_gap
#print axioms EDAB.Cutoff.forced_grid
#print axioms EDAB.Cutoff.cost_mono
#print axioms EDAB.Cutoff.prop7_rounding
#print axioms EDAB.Cutoff.prop8_nested
#print axioms EDAB.Cutoff.necessary
#print axioms EDAB.Cutoff.up_bounds
#print axioms EDAB.Cutoff.up_le
#print axioms EDAB.Cutoff.can_round
#print axioms EDAB.Cutoff.round_cost
#print axioms EDAB.Cutoff.sufficient
#print axioms EDAB.Cutoff.theorem9
#print axioms EDAB.Cutoff.no_dyadic_singleton
#print axioms EDAB.Cutoff.approximate
#print axioms EDAB.Cutoff.corollary13
#print axioms EDAB.Cutoff.stepUp_spec
#print axioms EDAB.Cutoff.prop8
#print axioms EDAB.Cutoff.prop7
#print axioms EDAB.Cutoff.prop7_fine
#print axioms EDAB.Cutoff.clear_cost
#print axioms EDAB.Cutoff.finite_cutoff
#print axioms EDAB.Cutoff.theorem9_from_denominators
#print axioms EDAB.Cutoff.real_abs_integer
#print axioms EDAB.Cutoff.signed_grid
#print axioms EDAB.Cutoff.near_far_eq_iff
#print axioms EDAB.Cutoff.near_far_lt_iff
#print axioms EDAB.Cutoff.near_abs
#print axioms EDAB.Cutoff.magnitude_nonneg
#print axioms EDAB.Cutoff.signed_step
#print axioms EDAB.Cutoff.map_signed
#print axioms EDAB.Cutoff.signed_fits
#print axioms EDAB.Cutoff.signed_atSteps
