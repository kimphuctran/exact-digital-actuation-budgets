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
