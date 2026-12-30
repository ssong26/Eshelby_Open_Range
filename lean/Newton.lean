import MaxP

/-! The Newton kernel as an integral of Gaussians, and `Δ(-1/(4π|x|)) = δ`. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R)

def sq (z : V) : ℝ := ∑ j, (z j)^2
theorem sq_eq (z : V) : sq z = (R z)^2 := by
  unfold sq Pole.R; rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
theorem sq_nonneg' (z : V) : 0 ≤ sq z := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem sq_smooth : ContDiff ℝ ∞ sq := by
  unfold sq
  exact ContDiff.sum fun j _ =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.pow 2)

/-- Gaussian `exp(-t²|z|²)` -/
def Ga (t : ℝ) (z : V) : ℝ := Real.exp (-(t^2 * sq z))
theorem Ga_smooth (t : ℝ) : ContDiff ℝ ∞ (Ga t) := by
  unfold Ga; exact (contDiff_const.mul sq_smooth).neg.exp
theorem Ga_pos (t : ℝ) (z : V) : 0 < Ga t z := Real.exp_pos _
theorem Ga_le (t : ℝ) (z : V) : Ga t z ≤ 1 := by
  unfold Ga; apply Real.exp_le_one_iff.mpr
  have := mul_nonneg (sq_nonneg t) (sq_nonneg' z); linarith

theorem Ga_prod (t : ℝ) (z : V) : Ga t z = ∏ j, Real.exp (-t^2 * (z j)^2) := by
  unfold Ga sq; rw [← Real.exp_sum, ← Finset.mul_sum]; congr 1; ring

theorem Ga_int {t : ℝ} (ht : t ≠ 0) : Integrable (Ga t) ∧ ∫ z, Ga t z = (Real.sqrt (Real.pi/t^2))^3 := by
  have h2 : 0 < t^2 := by positivity
  have e : Ga t = fun z : V => ∏ j, (fun (_ : Fin 3) (s : ℝ) => Real.exp (-t^2 * s^2)) j (z j) :=
    funext fun z => Ga_prod t z
  constructor
  · rw [e]
    exact Integrable.fintype_prod (f := fun (_ : Fin 3) (s : ℝ) => Real.exp (-t^2 * s^2))
      fun _ => integrable_exp_neg_mul_sq h2
  · rw [e]
    have := integral_fintype_prod_volume_eq_prod (fun (_ : Fin 3) (s : ℝ) => Real.exp (-t^2 * s^2))
    refine this.trans ?_
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem pd_smooth {g : V → ℝ} (h : ContDiff ℝ ∞ g) (j : Fin 3) : ContDiff ℝ ∞ (pd j g) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- integration by parts, smooth against test -/
theorem ibp_smooth {g φ : V → ℝ} (hg : ContDiff ℝ ∞ g) (h : Test φ) (j : Fin 3) :
    ∫ z, g z * pd j φ z = -∫ z, pd j g z * φ z := by
  have i1 : Integrable fun z => pd j g z * φ z :=
    ((pd_smooth hg j).continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport h.cpt.mul_left
  have i2 : Integrable fun z => g z * pd j φ z :=
    (hg.continuous.mul (h.pd j).smooth.continuous).integrable_of_hasCompactSupport (h.pd j).cpt.mul_left
  have i3 : Integrable fun z => g z * φ z :=
    (hg.continuous.mul h.smooth.continuous).integrable_of_hasCompactSupport h.cpt.mul_left
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
    (f := g) (g := φ) (v := Pi.single j 1) i1 i2 i3
    (fun x _ => hg.differentiable (by simp) x) (fun x _ => h.smooth.differentiable (by simp) x)

theorem ibp_El {g φ : V → ℝ} (hg : ContDiff ℝ ∞ g) (h : Test φ) (a : V) :
    ∫ z, g z * El a φ z = ∫ z, El a g z * φ z := by
  have i1 : ∀ j, Integrable fun z => g z * (a j * pd j (pd j φ) z) := fun j =>
    (hg.continuous.mul (continuous_const.mul ((h.pd j).pd j).smooth.continuous)).integrable_of_hasCompactSupport
      (((h.pd j).pd j).cpt.mul_left).mul_left
  have i2 : ∀ j, Integrable fun z => (a j * pd j (pd j g) z) * φ z := fun j =>
    ((continuous_const.mul (pd_smooth (pd_smooth hg j) j).continuous).mul
      h.smooth.continuous).integrable_of_hasCompactSupport h.cpt.mul_left
  unfold El
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [integral_finsetSum _ fun j _ => i1 j, integral_finsetSum _ fun j _ => i2 j]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ z, g z * (a j * pd j (pd j φ) z) = a j * (g z * pd j (pd j φ) z) := fun z => by ring
  have e2 : ∀ z, (a j * pd j (pd j g) z) * φ z = a j * (pd j (pd j g) z * φ z) := fun z => by ring
  simp only [e1, e2, integral_const_mul]
  rw [ibp_smooth hg (h.pd j), ibp_smooth (pd_smooth hg j) h, neg_neg]

theorem pd_Ga (t : ℝ) (j : Fin 3) (z : V) : pd j (Ga t) z = -2*t^2*z j*Ga t z := by
  have hsq : HasFDerivAt sq (∑ i, (2*z i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i)) z := by
    unfold sq
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := z)).pow 2
    refine this.congr_fderiv ?_
    ext v; simp
  have h := (HasFDerivAt.fun_neg (hsq.const_mul (t^2))).exp
  unfold pd
  rw [show Ga t = fun z => Real.exp (-(t^2*sq z)) from rfl, h.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  simp; ring

theorem pd2_Ga (t : ℝ) (j : Fin 3) (z : V) :
    pd j (pd j (Ga t)) z = (4*t^4*(z j)^2 - 2*t^2)*Ga t z := by
  have e : pd j (Ga t) = fun z => (-2*t^2*z j) * Ga t z := funext fun z => pd_Ga t j z
  have h1 : HasFDerivAt (fun z : V => -2*t^2*z j)
      ((-2*t^2) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := z)).const_mul _
  have h2 := ((Ga_smooth t).differentiable (by simp) z).hasFDerivAt
  have h := h1.mul h2
  have h3 := pd_Ga t j z
  unfold pd at h3
  rw [e]; unfold pd
  rw [show (fun z : V => -2*t^2*z j * Ga t z) = (fun z : V => -2*t^2*z j) * Ga t from rfl, h.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, h3,
    ContinuousLinearMap.proj_apply]
  simp; ring

theorem El_Ga (t : ℝ) (z : V) : El 1 (Ga t) z = (4*t^4*sq z - 6*t^2)*Ga t z := by
  unfold El sq
  simp only [pd2_Ga, Fin.sum_univ_three, Pi.one_apply]
  ring

theorem Ga_deriv (t : ℝ) (z : V) : HasDerivAt (fun t => t^3*Ga t z) (-(1/2)*El 1 (Ga t) z) t := by
  have h : HasDerivAt (fun t : ℝ => Ga t z) (Ga t z * -(2*t*sq z)) t := by
    unfold Ga
    have : HasDerivAt (fun t : ℝ => -(t^2*sq z)) (-(2*t*sq z)) t := by
      simpa using HasDerivAt.fun_neg ((hasDerivAt_pow 2 t).mul_const (sq z))
    exact this.exp
  refine ((hasDerivAt_pow 3 t).mul h).congr_deriv ?_
  rw [El_Ga]; simp; ring

/-- `1/|z|` as an integral of Gaussians -/
theorem Ga_Ioi {z : V} (hz : z ≠ 0) : IntegrableOn (fun t => Ga t z) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), Ga t z = Real.sqrt Real.pi/(2*R z) := by
  have hr := Pole.rpos hz
  have e : ∀ t, Ga t z = Real.exp (-(R z)^2*t^2) := fun t => by
    unfold Ga; rw [sq_eq]; congr 1; ring
  simp only [e]
  refine ⟨(integrable_exp_neg_mul_sq (by positivity)).integrableOn, ?_⟩
  rw [integral_gaussian_Ioi, Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq hr.le]
  field_simp

theorem invR_LI : LocallyIntegrable (fun z : V => 1/R z) volume := by
  refine Pole.homogeneous 1 (by norm_num) (fun z hz => ?_) (fun z _ a ha => ?_)
  · have hr := Pole.rpos hz
    fun_prop (disch := positivity)
  · rw [Pole.rs z a ha]; simp; ring

/-- Newton: `∫ Δφ/|z| = -4π φ(0)`. -/
theorem newton0 {φ : V → ℝ} (h : Test φ) : ∫ z, 1/R z * El 1 φ z = -(4*Real.pi)*φ 0 := by
  have hpi := Real.pi_pos
  obtain ⟨hEc, hEs⟩ := h.el 1
  have hiR : Integrable fun z => 1/R z * El 1 φ z := mul_tr_integrable invR_LI hEc hEs
  -- Fubini
  have hae : ∀ᵐ z : V, z ≠ 0 := (volume : Measure V).ae_ne 0
  have hFc : Continuous (Function.uncurry fun (z : V) (t : ℝ) => Ga t z * El 1 φ z) := by
    unfold Function.uncurry Ga
    have := sq_smooth.continuous
    fun_prop
  have hprod : Integrable (Function.uncurry fun (z : V) (t : ℝ) => Ga t z * El 1 φ z)
      ((volume : Measure V).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [integrable_prod_iff hFc.aestronglyMeasurable]
    constructor
    · filter_upwards [hae] with z hz
      exact Integrable.mul_const (Ga_Ioi hz).1 (El 1 φ z)
    · refine (hiR.norm.const_mul (Real.sqrt Real.pi/2)).congr ?_
      filter_upwards [hae] with z hz
      have hr := Pole.rpos hz
      simp only [Function.uncurry, norm_mul]
      rw [integral_mul_const]
      simp only [Real.norm_eq_abs, abs_of_pos (Ga_pos _ _)]
      rw [(Ga_Ioi hz).2, abs_of_pos (by positivity : 0 < 1/R z)]
      ring
  have hsw := integral_integral_swap hprod
  have e1 : ∫ z, ∫ t in Ioi (0:ℝ), Ga t z * El 1 φ z = Real.sqrt Real.pi/2 * ∫ z, 1/R z * El 1 φ z := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hae] with z hz
    have hr := Pole.rpos hz
    rw [integral_mul_const, (Ga_Ioi hz).2]; ring
  let A : ℝ → ℝ := fun t => ∫ z, t^3*Ga t z * φ z
  have e2 : ∀ t : ℝ, ∫ z, Ga t z * El 1 φ z = ∫ z, El 1 (Ga t) z * φ z := fun t => ibp_El (Ga_smooth t) h 1
  obtain ⟨C, B, hC, hB, hbd⟩ := compact_bound h.smooth.continuous h.cpt
  have hsqB : ∀ z : V, ‖z‖ ≤ B → sq z ≤ 3*B^2 := by
    intro z hz
    have : ∀ j, (z j)^2 ≤ B^2 := fun j => by
      apply sq_le_sq'
      · linarith [(abs_le.mp ((norm_le_pi_norm z j).trans hz)).1]
      · exact (abs_le.mp ((norm_le_pi_norm z j).trans hz)).2
    unfold sq; rw [Fin.sum_univ_three]; linarith [this 0, this 1, this 2]
  have hA' : ∀ t, HasDerivAt A (∫ z, -(1/2)*El 1 (Ga t) z * φ z) t := by
    intro t
    let D : ℝ := (4*(|t|+1)^4*(3*B^2) + 6*(|t|+1)^2)/2
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V)) (x₀ := t)
      (s := Metric.ball t 1)
      (F := fun t z => t^3*Ga t z * φ z)
      (F' := fun t z => -(1/2)*El 1 (Ga t) z * φ z)
      (bound := fun z => D * |φ z|)
      (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun t => ((continuous_const.mul (Ga_smooth t).continuous).mul
        h.smooth.continuous).aestronglyMeasurable)
      (((continuous_const.mul (Ga_smooth t).continuous).mul
        h.smooth.continuous).integrable_of_hasCompactSupport h.cpt.mul_left)
      (by
        have : Continuous (El 1 (Ga t)) := by
          have h1 := sq_smooth.continuous
          have h2 := (Ga_smooth t).continuous
          rw [funext (El_Ga t)]; fun_prop
        exact ((continuous_const.mul this).mul h.smooth.continuous).aestronglyMeasurable)
      (by
        refine Eventually.of_forall fun z s hs => ?_
        rw [Real.norm_eq_abs, abs_mul]
        by_cases hz : ‖z‖ ≤ B
        · gcongr
          have hs1 : |s| ≤ |t|+1 := by
            rw [Metric.mem_ball, Real.dist_eq] at hs
            have := abs_sub_abs_le_abs_sub s t; linarith
          have hq := hsqB z hz
          have hq0 := sq_nonneg' z
          have g1 := Ga_pos s z
          have g2 := Ga_le s z
          have s2 : s^2 ≤ (|t|+1)^2 := by rw [← sq_abs]; gcongr
          have s4 : s^4 ≤ (|t|+1)^4 := by
            have : s^4 = |s|^4 := ((by decide : Even 4).pow_abs s).symm
            rw [this]; gcongr
          rw [El_Ga, abs_mul, abs_mul, abs_of_pos g1]
          have h1 : abs (4*s^4*sq z - 6*s^2) ≤ 2*D := by
            simp only [D]
            have a1 : 0 ≤ 4*s^4*sq z := by positivity
            have a2 : 4*s^4*sq z ≤ 4*(|t|+1)^4*(3*B^2) := by gcongr
            have a3 : 0 ≤ 6*s^2 := by positivity
            rw [abs_le]; constructor <;> linarith
          have hD : 0 ≤ D := by positivity
          calc abs (-(1/2):ℝ) * (abs (4*s^4*sq z - 6*s^2) * Ga s z) ≤ (1/2) * (2*D*1) := by
                rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
                gcongr
            _ = D := by ring
        · rw [(hbd z).2 (not_le.mp hz)]; simp)
      (h.integrable.abs.const_mul D)
      (Eventually.of_forall fun z s _ => (Ga_deriv s z).mul_const (φ z))
    exact key.2
  have hAinf : Tendsto A atTop (𝓝 ((Real.sqrt Real.pi)^3 * φ 0)) := by
    have hG1 := Ga_int (t := 1) one_ne_zero
    have e3 : ∀ t : ℝ, 0 < t → A t = ∫ y, Ga 1 y * φ (t⁻¹ • y) := by
      intro t ht
      have := Measure.integral_comp_inv_smul_of_nonneg (volume : Measure V)
        (fun z => t^3*Ga t z*φ z) ht.le
      simp only [A]
      have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
        (fun y => Ga 1 y * φ (t⁻¹ • y)) t (hR := ht.le)
      have hf : Module.finrank ℝ V = 3 := by simp [V, JohnV4.V, LeanSolid.Math.Vector]
      rw [hf, smul_eq_mul] at hc
      have e4 : ∀ z : V, Ga 1 (t • z) * φ (t⁻¹ • t • z) = Ga t z * φ z := by
        intro z
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
        congr 1
        unfold Ga sq
        congr 2
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      simp only [e4] at hc
      have e5 : ∀ z : V, t^3*Ga t z*φ z = t^3*(Ga t z*φ z) := fun z => by ring
      simp only [e5]
      rw [integral_const_mul, hc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hlim : Tendsto (fun t : ℝ => ∫ y, Ga 1 y * φ (t⁻¹ • y)) atTop (𝓝 (∫ y, Ga 1 y * φ 0)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun y => Ga 1 y * C)
      · exact Eventually.of_forall fun t => ((Ga_smooth 1).continuous.mul
          (h.smooth.continuous.comp (continuous_const_smul _))).aestronglyMeasurable
      · refine Eventually.of_forall fun t => Eventually.of_forall fun y => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Ga_pos _ _)]
        exact mul_le_mul_of_nonneg_left (hbd _).1 (Ga_pos _ _).le
      · exact hG1.1.mul_const C
      · refine Eventually.of_forall fun y => Tendsto.const_mul _ ?_
        have : Tendsto (fun t : ℝ => t⁻¹ • y) atTop (𝓝 0) := by
          have h0 := tendsto_inv_atTop_zero (𝕜 := ℝ) |>.smul_const y
          rwa [zero_smul] at h0
        exact (h.smooth.continuous.tendsto 0).comp this
    rw [integral_mul_const, hG1.2] at hlim
    simp only [one_pow, div_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht using (e3 t ht).symm
  have hint : IntegrableOn (fun t => ∫ z, -(1/2)*El 1 (Ga t) z * φ z) (Ioi 0) := by
    have := (hprod.integral_prod_right).const_mul (-(1/2))
    refine this.congr (Eventually.of_forall fun t => ?_)
    simp only [Function.uncurry]
    rw [e2 t, ← integral_const_mul]
    congr 1; ext z; ring
  have hF := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun t _ => hA' t) hint hAinf
  have hA0 : A 0 = 0 := by simp [A]
  rw [hA0, sub_zero] at hF
  have e6 : ∫ t in Ioi (0:ℝ), ∫ z, Ga t z * El 1 φ z = -2*((Real.sqrt Real.pi)^3 * φ 0) := by
    rw [← hF, ← integral_const_mul]
    congr 1; ext t
    rw [e2 t, ← integral_const_mul]
    congr 1; ext z; ring
  rw [e1, e6] at hsw
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
  have hs2 : (Real.sqrt Real.pi)^2 = Real.pi := Real.sq_sqrt hpi.le
  have : Real.sqrt Real.pi * (∫ z, 1/R z * El 1 φ z) = Real.sqrt Real.pi*(-(4*(Real.sqrt Real.pi)^2)*φ 0) := by
    linarith
  have := mul_left_cancel₀ hs.ne' this
  rw [hs2] at this; exact this

end OpenRange
