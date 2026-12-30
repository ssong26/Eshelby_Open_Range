import Focal

/-! Nondegeneracy (Lemma 4.3), with a constant 1/8. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density)

theorem sq_le_norm (z : V) : sq z ≤ 3*‖z‖^2 := by
  have h : ∀ j, (z j)^2 ≤ ‖z‖^2 := fun j => by
    rw [← sq_abs]; gcongr; exact norm_le_pi_norm z j
  simp only [sq, Fin.sum_univ_three]; linarith [h 0, h 1, h 2]
theorem norm_le_sq (z : V) : ‖z‖^2 ≤ sq z := by
  rw [sq_eq]; gcongr; exact norm_le_R z

theorem mPsi_test {r : ℝ} (hr : r ≠ 0) (x : V) : Test (fun z => -tr (Psi 1) r x z) := by
  have h := (Psi_test (a := 1) (fun j => one_pos)).tr hr x
  exact ⟨h.smooth.neg, h.cpt.neg⟩

theorem mPsi_nonneg (r : ℝ) (x z : V) : 0 ≤ -tr (Psi 1) r x z := by
  have hm : Monotone G := monotone_of_deriv_nonneg (G_smooth.differentiable (by simp)) dG_nonneg
  have : G (qa 1 (r⁻¹ • (z - x))) ≤ 0 := by
    rw [← G_zero (le_max_right (qa 1 (r⁻¹ • (z - x))) 1)]; exact hm (le_max_left _ _)
  unfold tr Psi; linarith

theorem mPsi_zero {r : ℝ} (hr : 0 < r) {x z : V} (h : r^2 ≤ sq (z - x)) : tr (Psi 1) r x z = 0 := by
  unfold tr Psi
  rw [G_zero, zero_div]
  rw [← sq_qa]
  have : sq (r⁻¹ • (z - x)) = (r^2)⁻¹ * sq (z - x) := by
    simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  rw [this, ← div_eq_inv_mul, one_le_div (by positivity)]; exact h

theorem mPsi_pos {r : ℝ} (hr : 0 < r) {x z : V} (h : sq (z - x) < r^2) : 0 < -tr (Psi 1) r x z := by
  have : sq (r⁻¹ • (z - x)) = (r^2)⁻¹ * sq (z - x) := by
    simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow]
  have h1 : qa 1 (r⁻¹ • (z - x)) < 1 := by
    rw [← sq_qa, this, ← div_eq_inv_mul, div_lt_one (by positivity)]; exact h
  have : 0 < expNegInvGlue (1 - qa 1 (r⁻¹ • (z - x))) := expNegInvGlue.pos_of_pos (by linarith)
  unfold tr Psi G; linarith

/-- If `f` has a local maximum at `y₀` and `Δf ≥ 1_S` weakly near `y₀`, then `S` is null near `y₀`. -/
theorem no_max {f : V → ℝ} (hf : Continuous f) {y0 : V} {ρ : ℝ} (hρ : 0 < ρ)
    (hmax : ∀ y, sq (y - y0) < ρ^2 → f y ≤ f y0) {S : Set V} (hS : MeasurableSet S) {κ : ℝ} (hκ : 0 < κ)
    (hw : ∀ φ, Test φ → (∀ x, 0 ≤ φ x) → (∀ x, ρ^2 ≤ sq (x - y0) → φ x = 0) →
      κ * ∫ x in S, φ x ≤ ∫ x, f x * El 1 φ x) :
    ∀ᵐ x ∂(volume : Measure V), x ∈ S → ρ^2 ≤ sq (x - y0) := by
  have ha : ∀ j : Fin 3, 0 < (1 : V) j := fun j => one_pos
  have hη := eta_test ha
  let I := ∫ y, eta 1 y
  -- derivative of the mean
  have hd : ∀ r, 0 < r → r ≤ ρ → 0 ≤ deriv (W 1 f y0) r ∧
      (r⁻¹^2 * (κ * ∫ x in S, -tr (Psi 1) r y0 x)) ≤ deriv (W 1 f y0) r := by
    intro r hr hrρ
    have h1 := W_deriv ha hf.locallyIntegrable y0 hr
    rw [h1.deriv]
    have h2 := hw _ (mPsi_test hr.ne' y0) (fun x => mPsi_nonneg r y0 x) (fun x hx => by
      rw [mPsi_zero hr (le_trans (by gcongr) hx), neg_zero])
    have e : ∀ x, El 1 (fun z => -tr (Psi 1) r y0 z) x = -El 1 (tr (Psi 1) r y0) x := by
      intro x
      have hs := ((Psi_test ha).tr hr.ne' y0).smooth
      unfold El
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have a1 : pd j (fun z => -tr (Psi 1) r y0 z) = fun z => -pd j (tr (Psi 1) r y0) z := by
        ext z; unfold pd; rw [fderiv_fun_neg]; rfl
      have a2 : pd j (fun z => -pd j (tr (Psi 1) r y0) z) x = -pd j (pd j (tr (Psi 1) r y0)) x := by
        unfold pd; rw [fderiv_fun_neg]; rfl
      rw [a1, a2]; ring
    simp only [e, mul_neg, integral_neg] at h2
    have h3 : 0 ≤ ∫ x in S, -tr (Psi 1) r y0 x := integral_nonneg fun x => mPsi_nonneg r y0 x
    rw [integral_neg] at h3
    have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ r⁻¹^2 by positivity)
    have h5 : 0 ≤ r⁻¹^2 * (κ * -∫ x in S, tr (Psi 1) r y0 x) := by positivity
    rw [integral_neg]
    constructor <;> linarith
  have hW : ∀ r, 0 < r → W 1 f y0 r = ∫ y, f (y0 + r • y) * eta 1 y := fun r hr => W_eq 1 f y0 hr
  have hηi := hη.integrable
  have hfi : ∀ r : ℝ, Integrable fun y => f (y0 + r • y) * eta 1 y := fun r =>
    ((hf.comp (by fun_prop)).mul hη.smooth.continuous).integrable_of_hasCompactSupport hη.cpt.mul_left
  have hup : ∀ r, 0 < r → r ≤ ρ → W 1 f y0 r ≤ f y0 * I := by
    intro r hr hrρ
    rw [hW r hr]
    simp only [I]; rw [← integral_const_mul]
    refine integral_mono (hfi r) (hηi.const_mul _) fun y => ?_
    rcases le_or_gt (sq y) 1 with h | h
    · -- boundary points have eta = 0 or are inside
      rcases h.lt_or_eq with h | h
      · refine mul_le_mul_of_nonneg_right (hmax _ ?_) (eta_nonneg 1 y)
        have : sq (y0 + r • y - y0) = r^2 * sq y := by
          simp only [sq, add_sub_cancel_left, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        rw [this]
        calc r^2 * sq y < r^2 * 1 := by gcongr
          _ ≤ ρ^2 := by rw [mul_one]; gcongr
      · have hc : ContinuousAt (deriv G) 1 := dG_smooth.continuous.continuousAt
        have h0 : deriv G 1 = 0 := by
          have hz : Tendsto (deriv G) (𝓝[>] 1) (𝓝 0) :=
            tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with s hs using (dG_zero hs).symm)
          exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) hz
        unfold eta; rw [← sq_qa, h, h0]; simp
    · unfold eta; rw [← sq_qa, dG_zero h]; simp
  have hlim : Tendsto (W 1 f y0) (𝓝[>] 0) (𝓝 (f y0 * I)) := by
    have hK := qa_cpt ha
    have hc : Continuous fun r : ℝ => ∫ y in {y : V | qa 1 y ≤ 1}, f (y0 + r • y) * eta 1 y := by
      refine continuous_parametric_integral_of_continuous ?_ hK
      unfold Function.uncurry
      exact (hf.comp (by fun_prop)).mul (hη.smooth.continuous.comp continuous_snd)
    have e : ∀ r : ℝ, ∫ y in {y : V | qa 1 y ≤ 1}, f (y0 + r • y) * eta 1 y = ∫ y, f (y0 + r • y) * eta 1 y := fun r =>
      setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by
        unfold eta; rw [dG_zero (not_le.mp hy), mul_zero]
    simp only [e] at hc
    have h0 := hc.tendsto 0
    simp only [zero_smul, add_zero] at h0
    rw [integral_const_mul] at h0
    refine (h0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr using (hW r hr).symm
  have hdiff : ∀ r, 0 < r → DifferentiableAt ℝ (W 1 f y0) r := fun r hr =>
    (W_deriv ha hf.locallyIntegrable y0 hr).differentiableAt
  have hmono : MonotoneOn (W 1 f y0) (Ioc 0 ρ) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 ρ) (fun r hr => (hdiff r hr.1).continuousAt.continuousWithinAt)
      (fun r hr => ?_) (fun r hr => ?_)
    · rw [interior_Ioc] at hr; exact (hdiff r hr.1).differentiableWithinAt
    · rw [interior_Ioc] at hr; exact (hd r hr.1 hr.2.le).1
  have hconst : ∀ r ∈ Ioc 0 ρ, W 1 f y0 r = f y0 * I := by
    intro r hr
    refine le_antisymm (hup r hr.1 hr.2) (le_of_tendsto hlim ?_)
    filter_upwards [Ioc_mem_nhdsGT hr.1] with t ht using hmono ⟨ht.1, ht.2.trans hr.2⟩ hr ht.2
  have hz : ∀ r, 0 < r → r < ρ → ∫ x in S, -tr (Psi 1) r y0 x = 0 := by
    intro r hr hrρ
    have h1 : W 1 f y0 =ᶠ[𝓝 r] fun _ => f y0 * I := by
      filter_upwards [Ioo_mem_nhds hr hrρ] with t ht using hconst t ⟨ht.1, ht.2.le⟩
    have h2 := (hd r hr hrρ.le).2
    rw [h1.deriv_eq, deriv_const] at h2
    refine le_antisymm ?_ (integral_nonneg fun x => mPsi_nonneg r y0 x)
    by_contra hh
    rw [not_le] at hh
    have : 0 < r⁻¹^2 * (κ * ∫ x in S, -tr (Psi 1) r y0 x) := by positivity
    linarith
  have hall : ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure V), x ∈ S → (ρ*(1 - 1/(n+2)))^2 ≤ sq (x - y0) := by
    intro n
    have hn : (0:ℝ) < n + 2 := by positivity
    have h1 : (1:ℝ)/(n+2) < 1 := by rw [div_lt_one hn]; have : (0:ℝ) ≤ n := n.cast_nonneg; linarith
    have hr : 0 < ρ*(1 - 1/(n+2)) := mul_pos hρ (by linarith)
    have hr2 : ρ*(1 - 1/(n+2)) < ρ := by
      have : (0:ℝ) < 1/(n+2) := by positivity
      nlinarith
    have h2 := hz _ hr hr2
    have hi := (mPsi_test hr.ne' y0).integrable.integrableOn (s := S)
    rw [integral_eq_zero_iff_of_nonneg (fun x => mPsi_nonneg _ y0 x) hi] at h2
    filter_upwards [(ae_restrict_iff' hS).mp h2] with x hx hxS
    by_contra hh
    exact (mPsi_pos hr (not_le.mp hh)).ne' (hx hxS)
  filter_upwards [ae_all_iff.mpr hall] with x hx hxS
  have ht : Tendsto (fun n : ℕ => (ρ*(1 - 1/((n:ℝ)+2)))^2) atTop (𝓝 ((ρ*(1 - 0))^2)) := by
    refine ((tendsto_const_nhds.sub ?_).const_mul ρ).pow 2
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [sub_zero, mul_one] at ht
  exact le_of_tendsto' ht fun n => hx n hxS

theorem LipDom.outside {Ω : Set V} (ho : IsOpen Ω) (hL : LipDom Ω) {p : V} (hf : p ∈ frontier Ω)
    {W : Set V} (hW : W ∈ 𝓝 p) : (W ∩ (closure Ω)ᶜ).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h1 : p ∈ interior (closure Ω) := by
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [hW] with x hx
    by_contra hh
    exact (h ▸ (⟨hx, hh⟩ : x ∈ W ∩ (closure Ω)ᶜ) : x ∈ (∅ : Set V))
  rw [hL.interior_closure ho] at h1
  rw [ho.frontier_eq] at hf; exact hf.2 h1

section
variable {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty)
    {c : ℝ} (hc : c < 0) {p : V} {d : ℝ} (hF : ∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d)
    {A : Mat} {b : V} {e : ℝ} (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0)
include ho hb hL hn hc hF hK

theorem theta_out {φ : V → ℝ} (h : Test φ) (h0 : ∀ x, 0 ≤ φ x) :
    ∫ x in Ωᶜ, φ x ≤ ∫ x, (TT c (chi Ω) x + quad A b e x) * El 1 φ x := by
  have h1 := theta_sub ho hb hF hK hc hL hn h h0
  rw [← integral_add_compl ho.measurableSet h.integrable] at h1
  linarith

/-- Lemma 4.3 -/
theorem nondeg {x1 : V} (hx1 : x1 ∈ frontier Ω) {r : ℝ} (hr : 0 < r) :
    ∃ y, sq (y - x1) ≤ (2*r)^2 ∧ r^2/8 ≤ TT c (chi Ω) y + quad A b e y := by
  let Th := fun x => TT c (chi Ω) x + quad A b e x
  have hTc : Continuous Th := (theta_subh ho hb hL hn hc hF hK).cont
  have hz0 : closure Ω ⊆ {x | Th x = 0} := closure_minimal (fun x hx => hK x hx) (isClosed_eq hTc continuous_const)
  have hz : ∀ x ∈ closure Ω, Th x = 0 := fun x hx => hz0 hx
  have hsc : Continuous sq := by unfold sq; fun_prop
  have hcm : MeasurableSet (closure Ω)ᶜ := isClosed_closure.measurableSet.compl
  have hsub : (closure Ω)ᶜ ⊆ Ωᶜ := compl_subset_compl.mpr subset_closure
  -- a point outside with nonnegative value
  have h1 : ∃ x, x ∉ closure Ω ∧ sq (x - x1) < (r/2)^2 ∧ 0 ≤ Th x := by
    by_contra hh
    push Not at hh
    have h2 := no_max hTc (y0 := x1) (ρ := r/2) (by positivity) (fun y hy => by
      rw [hz x1 (frontier_subset_closure hx1)]
      by_cases h : y ∈ closure Ω
      · exact (hz y h).le
      · exact (hh y h hy).le) hcm one_pos (fun φ h h0 _ => by
        rw [one_mul]
        exact (setIntegral_mono_set h.integrable.integrableOn (Eventually.of_forall h0) (Eventually.of_forall fun x hx => hsub hx)).trans
          (theta_out ho hb hL hn hc hF hK h h0))
    let O := {x : V | sq (x - x1) < (r/2)^2} ∩ (closure Ω)ᶜ
    have hO : IsOpen O := (isOpen_lt (hsc.comp (by fun_prop)) continuous_const).inter isClosed_closure.isOpen_compl
    have hne : O.Nonempty := hL.outside ho hx1
      ((isOpen_lt (hsc.comp (by fun_prop)) continuous_const).mem_nhds (by simp [sq]; positivity))
    refine (hO.measure_pos volume hne).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.mp h2))
    exact fun h => absurd (h hy.2) (not_le.mpr hy.1)
  obtain ⟨x, hxo, hxd, hx0⟩ := h1
  by_contra hh
  push Not at hh
  let q := fun y => sq (y - x)
  let h := fun y => Th y - 1/8 * q y
  have hqc : Continuous q := hsc.comp (by fun_prop)
  have hhc : Continuous h := hTc.sub (continuous_const.mul hqc)
  have hK1 : IsCompact ({y : V | sq (y - x) ≤ r^2} ∩ Ωᶜ) := by
    refine IsCompact.inter_right ?_ ho.isClosed_compl
    refine (isCompact_closedBall x r).of_isClosed_subset (isClosed_le hqc continuous_const) fun y hy => ?_
    rw [mem_closedBall_iff_norm]
    exact abs_le_of_sq_le_sq' ((norm_le_sq _).trans hy) hr.le |>.2
  have hxΩ : x ∉ Ω := fun h => hxo (subset_closure h)
  obtain ⟨y0, hy0, hm⟩ := hK1.exists_isMaxOn ⟨x, by simp [sq]; positivity, hxΩ⟩ hhc.continuousOn
  have hv : 0 ≤ h y0 := by
    refine le_trans ?_ (hm (show x ∈ {y : V | sq (y - x) ≤ r^2} ∩ Ωᶜ from ⟨by simp [sq]; positivity, hxΩ⟩))
    simp only [h, q, sub_self]
    have : sq (0 : V) = 0 := by simp [sq]
    rw [this]; linarith
  have tri : ∀ a b : V, sq (a + b) ≤ (R a + R b)^2 := by
    intro a b; rw [sq_eq]
    have : R (a+b) ≤ R a + R b := by
      apply abs_le_of_sq_le_sq' _ (add_nonneg (R_nonneg a) (R_nonneg b)) |>.2
      have h1 := dot_CS a b
      have h2 : a ⬝ᵥ b ≤ R a * R b := by
        apply abs_le_of_sq_le_sq' _ (mul_nonneg (R_nonneg a) (R_nonneg b)) |>.2
        rw [mul_pow]; exact h1
      have h3 := R_sq (a+b); have h4 := R_sq a; have h5 := R_sq b
      simp only [dotProduct, Fin.sum_univ_three, Pi.add_apply] at h2 h3
      nlinarith
    exact pow_le_pow_left₀ (R_nonneg _) this 2
  have hRr : ∀ {z : V} {t : ℝ}, 0 ≤ t → sq z ≤ t^2 → R z ≤ t := fun ht h =>
    abs_le_of_sq_le_sq' (by rwa [sq_eq] at h) ht |>.2
  have hin : sq (y0 - x) < r^2 := by
    refine lt_of_le_of_ne hy0.1 fun heq => ?_
    have h3 : sq (y0 - x1) ≤ (2*r)^2 := by
      have h4 := tri (y0 - x) (x - x1)
      rw [sub_add_sub_cancel] at h4
      refine h4.trans ?_
      have := hRr hr.le hy0.1; have := hRr (t := r/2) (by positivity) hxd.le
      have := R_nonneg (y0 - x); have := R_nonneg (x - x1)
      gcongr; linarith
    have h5 := hh y0 h3
    have : h y0 = Th y0 - 1/8*r^2 := by simp only [h, q, heq]
    have : Th y0 < r^2/8 := h5
    linarith
  have hno : y0 ∉ closure Ω := by
    intro hc'
    have h3 : h y0 = -(1/8 * sq (y0 - x)) := by simp only [h, q]; rw [hz y0 hc']; ring
    have h4 : 0 < sq (y0 - x) := by
      rw [sq_eq]; have := Pole.rpos (sub_ne_zero.mpr (fun h => hxo (h ▸ hc') : y0 ≠ x)); positivity
    linarith
  -- interior maximum
  let O := {y : V | sq (y - x) < r^2} ∩ (closure Ω)ᶜ
  have hO : IsOpen O := (isOpen_lt hqc continuous_const).inter isClosed_closure.isOpen_compl
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hO y0 ⟨hin, hno⟩
  have hρO : ∀ y, sq (y - y0) < ρ^2 → y ∈ O := fun y hy => hball (by
    rw [mem_ball_iff_norm]; exact abs_lt_of_sq_lt_sq' ((norm_le_sq _).trans_lt hy) hρ.le |>.2)
  have h2 := no_max hhc (y0 := y0) hρ (fun y hy => hm ⟨le_of_lt (show sq (y - x) < r^2 from (hρO y hy).1), fun h => (hρO y hy).2 (subset_closure h)⟩)
    (S := univ) MeasurableSet.univ (κ := 1/4) (by norm_num) (fun φ hφ h0 hs => by
      have a1 := theta_out ho hb hL hn hc hF hK hφ h0
      have a2 : ∫ x in Ωᶜ, φ x = ∫ x, φ x := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro y hy
        by_contra hne
        have : ¬ ρ^2 ≤ sq (y - y0) := fun h => hne (hs y h)
        exact (hρO y (not_le.mp this)).2 (subset_closure (not_not.mp hy))
      have hq : q = quad 1 (-(2:ℝ) • x) (sq x) := by
        ext y; simp only [q, sq, quad, one_mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have a3 := quad_El 1 (-(2:ℝ) • x) (sq x) hφ
      rw [← hq, trace_one, Fintype.card_fin] at a3
      have i1 : Integrable fun y => Th y * El 1 φ y :=
        (hTc.mul (hφ.el 1).1).integrable_of_hasCompactSupport (hφ.el 1).2.mul_left
      have i2 : Integrable fun y => q y * El 1 φ y :=
        (hqc.mul (hφ.el 1).1).integrable_of_hasCompactSupport (hφ.el 1).2.mul_left
      have a4 : ∫ y, h y * El 1 φ y = (∫ y, Th y * El 1 φ y) - 1/8 * ∫ y, q y * El 1 φ y := by
        rw [← integral_const_mul, ← integral_sub i1 (i2.const_mul _)]
        congr 1; ext y; simp only [h]; ring
      rw [a4, a3, setIntegral_univ]
      rw [a2] at a1
      have a5 : ∫ x, φ x ≤ ∫ y, Th y * El 1 φ y := a1
      push_cast; linarith)
  let B := {y : V | sq (y - y0) < ρ^2}
  have hB : IsOpen B := isOpen_lt (hsc.comp (by fun_prop)) continuous_const
  refine (hB.measure_pos volume ⟨y0, by simp [B, sq]; positivity⟩).ne' (measure_mono_null (fun y hy => ?_) (ae_iff.mp h2))
  exact fun h => absurd (h (mem_univ y)) (not_le.mpr hy)
end
end OpenRange
