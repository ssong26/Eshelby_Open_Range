import Rot

/-! Lemma 2.1 of the paper: the potential of an ellipsoid as an integral over plane sections. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-- `(1/(4π|z|)) (1 + δ (1 - z₃²/|z|²))` -/
def kap (δ : ℝ) (z : V) : ℝ := 1/(4*Real.pi*R z)*(1 + δ*(1 - (z 2)^2/(R z)^2))
def wt (δ : ℝ) (o : V) : ℝ := (1 + 2*δ*(o 2)^2)*Ga 1 o

theorem kap_LI (δ : ℝ) : LocallyIntegrable (kap δ) volume := by
  have hp := Real.pi_pos
  refine Pole.homogeneous 1 (by norm_num) (fun z hz => ?_) (fun z hz a ha => ?_)
  · have hr := Pole.rpos hz
    unfold kap; fun_prop (disch := positivity)
  · have hr := Pole.rpos hz
    unfold kap; rw [Pole.rs z a ha]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp

theorem wt_cont (δ : ℝ) : Continuous (wt δ) := by
  have := (Ga_smooth 1).continuous; unfold wt; fun_prop

theorem wt_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (o : V) : 0 ≤ wt δ o := by
  have := Ga_pos 1 o; unfold wt; positivity

theorem wt_le {δ : ℝ} (hδ : 0 ≤ δ) (o : V) : wt δ o ≤ (1 + 4*δ) * Ga (1/2) o := by
  have h1 := sq_Ga o; have h2 := Ga_half o; have g := Ga_pos 1 o
  have h3 : (o 2)^2 * Ga 1 o ≤ sq o * Ga 1 o := by gcongr; exact coord_sq_le o 2
  unfold wt
  have h4 : 2*δ*((o 2)^2 * Ga 1 o) ≤ 2*δ*(2*Ga (1/2) o) :=
    mul_le_mul_of_nonneg_left (h3.trans h1) (by positivity)
  linarith

/-- Gaussian smoothing of the delta on planes, exact value -/
theorem plane_gauss (δ : ℝ) {z : V} (hz : z ≠ 0) (n : ℝ) :
    ∫ o : V, wt δ o * Real.exp (-(n^2*(o ⬝ᵥ z)^2)) =
      GI/Real.sqrt (1+n^2*(R z)^2) * (1 + δ*(1 - (z 2)^2/(R z)^2 + (z 2)^2/(R z)^2/(1+n^2*(R z)^2))) := by
  have hr := Pole.rpos hz
  let m := 1+n^2*(R z)^2
  have hm : 0 < m := by positivity
  let μ := Real.sqrt m
  have hμ : 0 < μ := Real.sqrt_pos.mpr hm
  have hμ2 : μ^2 = m := Real.sq_sqrt hm.le
  obtain ⟨O, hO, hOe⟩ := exists_orth (u := (R z)⁻¹ • z) (by
    have : sq ((R z)⁻¹ • z) = (R z)⁻¹^2 * sq z := by
      simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [this, sq_eq]; field_simp)
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.mp hO
  let D : V := ![1, 1, μ⁻¹]
  let A : Mat := O * diagonal D
  have hdetD : (diagonal D).det = μ⁻¹ := by rw [det_diagonal]; simp [D, Fin.prod_univ_three]
  have hAd : |A.det| = μ⁻¹ := by
    rw [det_mul, abs_mul, orth_det hO, hdetD, one_mul, abs_of_pos (inv_pos.mpr hμ)]
  have hA0 : A.det ≠ 0 := by intro h; rw [h, abs_zero] at hAd; exact (inv_pos.mpr hμ).ne hAd
  have hmi := mat_int hA0 (fun o : V => wt δ o * Real.exp (-(n^2*(o ⬝ᵥ z)^2)))
  have hAv : ∀ v : V, A *ᵥ v = O *ᵥ (fun j => D j * v j) := by
    intro v; rw [← mulVec_mulVec]; congr 1; ext j; rw [mulVec_diagonal]
  have hz' : z = R z • (O *ᵥ ez) := by rw [hOe, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hdot : ∀ v : V, (A *ᵥ v) ⬝ᵥ z = R z * (μ⁻¹ * v 2) := by
    intro v
    conv_lhs => rw [hz']
    rw [dotProduct_smul, smul_eq_mul, hAv]; congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
    simp [ez, D]
  have hsq : ∀ v : V, sq (A *ᵥ v) = v 0^2 + v 1^2 + (μ⁻¹*v 2)^2 := by
    intro v; rw [hAv, orth_sq hO]; simp [sq, Fin.sum_univ_three, D]
  have e : ∀ v : V, wt δ (A *ᵥ v) * Real.exp (-(n^2*((A *ᵥ v) ⬝ᵥ z)^2)) =
      (1 + (2*δ)*((A 2) ⬝ᵥ v)^2) * Ga 1 v := by
    intro v
    have h1 : (A *ᵥ v) 2 = (A 2) ⬝ᵥ v := rfl
    unfold wt
    rw [mul_assoc, h1]; congr 1
    unfold Ga; rw [← Real.exp_add, hsq, hdot]; congr 1
    have h2 : μ⁻¹^2 * m = 1 := by rw [← hμ2]; field_simp
    simp only [sq, Fin.sum_univ_three]
    have h3 : m = 1 + n^2*(R z)^2 := rfl
    rw [h3] at h2
    linear_combination (v 2)^2 * (-h2)
  simp only [e] at hmi
  rw [gmoment, hAd, inv_inv] at hmi
  have hq : sq (A 2) = 1 - (z 2)^2/(R z)^2 + (z 2)^2/(R z)^2/m := by
    have h1 : O 2 0^2 + O 2 1^2 + O 2 2^2 = 1 := by
      have := congrFun (congrFun hO' 2) 2
      simp [Matrix.mul_apply, Fin.sum_univ_three] at this; nlinarith
    have h2 : O 2 2 = z 2/R z := by
      have := congrFun hOe 2
      simp [ez] at this; rw [this]; field_simp
    have h3 : ∀ j, A 2 j = O 2 j * D j := fun j => by simp [A, mul_diagonal]
    have h4 : μ⁻¹^2 = 1/m := by rw [← hμ2]; field_simp
    simp only [sq, Fin.sum_univ_three, h3]
    simp only [D, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.cons_val]
    rw [mul_pow, mul_pow, mul_pow, h4]
    have h5 : (z 2)^2/(R z)^2 = O 2 2^2 := by rw [h2, div_pow]
    rw [h5]; linear_combination h1
  rw [hq] at hmi
  have : ∫ o : V, wt δ o * Real.exp (-(n^2*(o ⬝ᵥ z)^2)) =
      μ⁻¹*(GI * (1 + 2*δ/2*(1 - (z 2)^2/(R z)^2 + (z 2)^2/(R z)^2/m))) := by
    rw [hmi]; field_simp
  rw [this]
  change _ = GI/μ * (1 + δ*(1 - (z 2)^2/(R z)^2 + (z 2)^2/(R z)^2/m))
  field_simp

theorem plane_lim (δ : ℝ) {z : V} (hz : z ≠ 0) :
    Tendsto (fun n : ℕ => (n:ℝ) * ∫ o : V, wt δ o * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ z)^2))) atTop
      (𝓝 (GI*(4*Real.pi)*kap δ z)) := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  simp only [plane_gauss δ hz]
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h0 : Tendsto (fun n : ℕ => ((n:ℝ)^2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp hn)
  have h1 : Tendsto (fun n : ℕ => (Real.sqrt (((n:ℝ)^2)⁻¹ + (R z)^2))⁻¹) atTop (𝓝 (R z)⁻¹) := by
    have : Tendsto (fun n : ℕ => Real.sqrt (((n:ℝ)^2)⁻¹ + (R z)^2)) atTop (𝓝 (R z)) := by
      have h2 := (h0.add_const ((R z)^2)).sqrt
      rwa [zero_add, Real.sqrt_sq hr.le] at h2
    exact this.inv₀ hr.ne'
  have h2 : Tendsto (fun n : ℕ => (1+(n:ℝ)^2*(R z)^2)⁻¹) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ _ ?_)
    exact ((tendsto_pow_atTop two_ne_zero).comp hn).atTop_mul_const (by positivity)
  have h3 := (h1.const_mul GI).mul (((h2.const_mul ((z 2)^2/(R z)^2)).const_add (1 - (z 2)^2/(R z)^2)).const_mul δ |>.const_add 1)
  have e : GI*(4*Real.pi)*kap δ z = GI*(R z)⁻¹*(1 + δ*(1 - (z 2)^2/(R z)^2 + (z 2)^2/(R z)^2*0)) := by
    unfold kap; field_simp; ring
  rw [e]
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn0
  have h4 : Real.sqrt (1+(n:ℝ)^2*(R z)^2) = n * Real.sqrt (((n:ℝ)^2)⁻¹ + (R z)^2) := by
    rw [show 1+(n:ℝ)^2*(R z)^2 = (n:ℝ)^2*(((n:ℝ)^2)⁻¹ + (R z)^2) by field_simp,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hn1.le]
  have h5 : 0 < Real.sqrt (((n:ℝ)^2)⁻¹ + (R z)^2) := Real.sqrt_pos.mpr (by positivity)
  rw [← div_eq_mul_inv ((z 2)^2/(R z)^2), h4]
  field_simp

theorem plane_bound {δ : ℝ} (hδ : 0 ≤ δ) {z : V} (hz : z ≠ 0) (n : ℕ) :
    |(n:ℝ) * ∫ o : V, wt δ o * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ z)^2))| ≤ GI*(1+δ)*(1/R z) := by
  have hr := Pole.rpos hz
  have hG := GI_pos
  rw [plane_gauss δ hz]
  let m := 1+(n:ℝ)^2*(R z)^2
  have hm : 0 < m := by positivity
  have hm1 : 1 ≤ m := by have : 0 ≤ (n:ℝ)^2*(R z)^2 := by positivity
                         simp only [m]; linarith
  let p := (z 2)^2/(R z)^2
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity), ← sq_abs (z 2)]; gcongr; exact coord_le_R z 2
  have h1 : (n:ℝ) * R z ≤ Real.sqrt m := by
    apply Real.le_sqrt_of_sq_le; simp only [m]; nlinarith
  have hs : 0 < Real.sqrt m := Real.sqrt_pos.mpr hm
  have hpm : p/m ≤ p := div_le_self hp0 hm1
  have hpm0 : 0 ≤ p/m := by positivity
  change |(n:ℝ) * (GI/Real.sqrt m * (1 + δ*(1 - p + p/m)))| ≤ _
  have h2 : 0 ≤ 1 + δ*(1 - p + p/m) := by
    have : 0 ≤ δ*(1 - p + p/m) := mul_nonneg hδ (by linarith)
    linarith
  rw [abs_of_nonneg (by positivity)]
  have h3 : (n:ℝ)/Real.sqrt m ≤ 1/R z := by rw [div_le_div_iff₀ hs hr]; linarith
  have h4 : 1 + δ*(1 - p + p/m) ≤ 1+δ := by
    have : δ*(1 - p + p/m) ≤ δ*1 := by gcongr; linarith
    linarith
  calc (n:ℝ) * (GI/Real.sqrt m * (1 + δ*(1 - p + p/m))) = GI*((1 + δ*(1 - p + p/m))*((n:ℝ)/Real.sqrt m)) := by ring
    _ ≤ GI*((1+δ)*(1/R z)) := by gcongr
    _ = _ := by ring

/-! ### one-dimensional limit -/
def cut (s : ℝ) : ℝ := max 0 (1 - s^2)
theorem cut_cont : Continuous cut := by unfold cut; fun_prop
theorem cut_nonneg (s : ℝ) : 0 ≤ cut s := le_max_left _ _
theorem cut_le (s : ℝ) : cut s ≤ 1 := max_le zero_le_one (by nlinarith [sq_nonneg s])

theorem cut_Icc (f : ℝ → ℝ) : ∫ s in Icc (-1:ℝ) 1, Real.pi*(1-s^2)*f s = Real.pi * ∫ s, cut s * f s := by
  rw [← integral_const_mul, ← integral_indicator measurableSet_Icc]
  congr 1; ext s
  by_cases h : s ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem h]
    have : 0 ≤ 1 - s^2 := by have := h.1; have := h.2; nlinarith
    unfold cut; rw [max_eq_right this]; ring
  · rw [indicator_of_notMem h]
    have : 1 - s^2 ≤ 0 := by
      by_contra hh
      exact h (abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)))
    unfold cut; rw [max_eq_left this]; ring

theorem line_sub {σ h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) :
    ∫ s, cut s * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(σ - h*s)^2))) =
      1/h * ∫ t, cut ((σ - t/n)/h) * Real.exp (-t^2) := by
  have hn1 : (0:ℝ) < n := by exact_mod_cast hn
  let F : ℝ → ℝ := fun t => cut ((σ - t/n)/h) * ((n:ℝ) * Real.exp (-t^2))
  have h1 := Measure.integral_comp_mul_left (fun s => F (n*σ - s)) (n*h)
  rw [integral_sub_left_eq_self F] at h1
  have e : ∀ s : ℝ, F (n*σ - n*h*s) = cut s * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(σ - h*s)^2))) := by
    intro s; simp only [F]
    rw [show (σ - (n*σ - n*h*s)/n)/h = s by field_simp; ring,
      show -(n*σ - n*h*s)^2 = -((n:ℝ)^2*(σ - h*s)^2) by ring]
  simp only [e] at h1
  rw [h1, abs_of_pos (by positivity), smul_eq_mul]
  have e2 : ∀ t, F t = n * (cut ((σ - t/n)/h) * Real.exp (-t^2)) := fun t => by simp only [F]; ring
  simp only [e2]
  rw [integral_const_mul]; field_simp

theorem gauss1 : Integrable (fun t : ℝ => Real.exp (-t^2)) ∧ ∫ t : ℝ, Real.exp (-t^2) = Real.sqrt Real.pi := by
  have h1 := integrable_exp_neg_mul_sq one_pos
  have h2 := integral_gaussian 1
  simp only [neg_mul, one_mul, div_one] at h1 h2
  exact ⟨h1, h2⟩

theorem line_lim {σ h : ℝ} (hh : 0 < h) :
    Tendsto (fun n : ℕ => ∫ s, cut s * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(σ - h*s)^2)))) atTop
      (𝓝 (Real.sqrt Real.pi/h * cut (σ/h))) := by
  have h1 : Tendsto (fun n : ℕ => ∫ t, cut ((σ - t/n)/h) * Real.exp (-t^2)) atTop
      (𝓝 (∫ t, cut (σ/h) * Real.exp (-t^2))) := by
    apply tendsto_integral_of_dominated_convergence (fun t => Real.exp (-t^2))
    · intro n; have := cut_cont; exact (by fun_prop : Continuous _).aestronglyMeasurable
    · exact gauss1.1
    · refine fun n => Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (cut_le _)
    · refine Eventually.of_forall fun t => Tendsto.mul_const _ ?_
      have : Tendsto (fun n : ℕ => (σ - t/n)/h) atTop (𝓝 (σ/h)) := by
        have := ((tendsto_const_div_atTop_nhds_zero_nat t).const_sub σ).div_const h
        rwa [sub_zero] at this
      exact (cut_cont.tendsto _).comp this
  rw [integral_const_mul, gauss1.2] at h1
  have h2 := h1.const_mul (1/h)
  rw [show Real.sqrt Real.pi/h * cut (σ/h) = 1/h * (cut (σ/h) * Real.sqrt Real.pi) by ring]
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn using (line_sub hh hn).symm

theorem line_bound {σ h : ℝ} (hh : 0 < h) (n : ℕ) :
    |∫ s, cut s * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(σ - h*s)^2)))| ≤ Real.sqrt Real.pi/h := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp; positivity
  · rw [line_sub hh hn, abs_mul, abs_of_pos (by positivity)]
    have : |∫ t, cut ((σ - t/n)/h) * Real.exp (-t^2)| ≤ Real.sqrt Real.pi := by
      rw [← gauss1.2, ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le gauss1.1
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (cut_nonneg _) (Real.exp_pos _).le)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (cut_le _)
    calc 1/h * _ ≤ 1/h * Real.sqrt Real.pi := by gcongr
      _ = _ := by ring

/-! ### matrices -/
theorem mat_bound (A : Mat) : ∃ C, 0 < C ∧ ∀ v : V, R (A *ᵥ v) ≤ C * R v := by
  let S := ∑ i, ∑ j, |A i j|
  have hS : 0 ≤ S := by positivity
  have hrow : ∀ (v : V) i, |(A *ᵥ v) i| ≤ S * R v := by
    intro v i
    have : |(A *ᵥ v) i| ≤ ∑ j, |A i j| * R v := by
      have q : |∑ j, A i j * v j| ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      refine q.trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (coord_le_R v j) (abs_nonneg _)
    rw [← Finset.sum_mul] at this
    refine this.trans ?_
    gcongr
    · exact R_nonneg v
    · exact Finset.single_le_sum (f := fun i => ∑ j, |A i j|) (fun _ _ => by positivity) (Finset.mem_univ i)
  refine ⟨2*S+1, by positivity, fun v => ?_⟩
  have h0 := R_nonneg v
  apply abs_le_of_sq_le_sq' _ (by positivity) |>.2
  rw [R_sq]
  have h : ∀ i, ((A *ᵥ v) i)^2 ≤ (S * R v)^2 := fun i => by
    rw [← sq_abs]; gcongr; exact hrow v i
  have := h 0; have := h 1; have := h 2
  have h5 : (S*R v)^2*3 ≤ ((2*S+1)*R v)^2 := by
    rw [mul_pow, mul_pow]
    have : S^2*3 ≤ (2*S+1)^2 := by nlinarith
    nlinarith [sq_nonneg (R v)]
  linarith

theorem mat_lower {B : Mat} (hB : B.det ≠ 0) : ∃ c, 0 < c ∧ ∀ v : V, c * R v ≤ R (B *ᵥ v) := by
  obtain ⟨C, hC, h⟩ := mat_bound B⁻¹
  refine ⟨C⁻¹, by positivity, fun v => ?_⟩
  have := h (B *ᵥ v)
  rw [mulVec_mulVec, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), one_mulVec] at this
  rwa [inv_mul_le_iff₀ hC]

theorem Ga_R_int {t : ℝ} (ht : t ≠ 0) : Integrable fun o : V => Ga t o * (1/R o) := by
  have hc := (Ga_smooth t).continuous
  have h1 := Integrable.add (((integrable_indicator_iff (isCompact_closedBall (0:V) 1).measurableSet).mpr
    (invR_LI.integrableOn_isCompact (isCompact_closedBall (0:V) 1)))) (Ga_int ht).1
  refine Integrable.mono' h1 (hc.aestronglyMeasurable.mul invR_LI.aestronglyMeasurable) (Eventually.of_forall fun o => ?_)
  have g := Ga_pos t o
  have hr := R_nonneg o
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  change _ ≤ (Metric.closedBall (0:V) 1).indicator (fun z => 1/R z) o + Ga t o
  by_cases h : o ∈ Metric.closedBall (0:V) 1
  · rw [indicator_of_mem h]
    have : Ga t o * (1/R o) ≤ 1 * (1/R o) := by gcongr; exact Ga_le t o
    linarith
  · rw [indicator_of_notMem h, zero_add]
    rw [mem_closedBall_zero_iff, not_le] at h
    have h2 : 1 < R o := h.trans_le (norm_le_R o)
    have : 1/R o ≤ 1 := by rw [div_le_one (by linarith)]; exact h2.le
    calc _ ≤ Ga t o * 1 := by gcongr
      _ = _ := mul_one _

/-- all weighted integrals over directions converge -/
theorem wt_int {δ : ℝ} (hδ : 0 ≤ δ) {B : Mat} (hB : B.det ≠ 0) {f : V → ℝ} (hf : AEStronglyMeasurable f volume)
    {C : ℝ} (hC : ∀ o, |f o| ≤ C * (1/R (Bᵀ *ᵥ o))) : Integrable fun o => wt δ o * f o := by
  obtain ⟨c, hc, hl⟩ := mat_lower (B := Bᵀ) (by rwa [det_transpose])
  have hC0 : ∀ o : V, o ≠ 0 → 0 ≤ C := by
    intro o h0
    have h1 := (abs_nonneg _).trans (hC o)
    have hr : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hc (Pole.rpos h0)) (hl o)
    by_contra hh
    have := mul_neg_of_neg_of_pos (not_le.mp hh) (show 0 < 1/R (Bᵀ *ᵥ o) by positivity)
    linarith
  refine Integrable.mono' ((Ga_R_int (t := 1/2) (by norm_num)).const_mul ((1+4*δ)*(C/c)))
    ((wt_cont δ).aestronglyMeasurable.mul hf) ?_
  filter_upwards [(volume : Measure V).ae_ne 0] with o h0
  have hr := Pole.rpos h0
  have hC0 := hC0 o h0
  have h1 : 1/R (Bᵀ *ᵥ o) ≤ 1/(c*R o) := one_div_le_one_div_of_le (by positivity) (hl o)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ o)]
  calc wt δ o * |f o| ≤ ((1+4*δ)*Ga (1/2) o) * (C*(1/(c*R o))) := by
        have g := Ga_pos (1/2) o
        have := wt_nonneg hδ o
        gcongr
        · exact wt_le hδ o
        · exact (hC o).trans (by gcongr)
    _ = _ := by field_simp

/-! ### the formula -/
/-- the ellipsoid `B(ball)` -/
def EB (B : Mat) : Set V := {y | R (B⁻¹ *ᵥ y) < 1}

theorem EB_open (B : Mat) : IsOpen (EB B) :=
  isOpen_lt (Pole.Rc.comp (by unfold mulVec dotProduct; fun_prop)) continuous_const

theorem EB_mem {B : Mat} (hB : B.det ≠ 0) (v : V) : B *ᵥ v ∈ EB B ↔ R v < 1 := by
  unfold EB
  rw [mem_ofPred_eq, mulVec_mulVec, nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB), one_mulVec]

theorem EB_bdd {B : Mat} (hB : B.det ≠ 0) : Bornology.IsBounded (EB B) := by
  obtain ⟨C, hC, h⟩ := mat_bound B
  refine (Metric.isBounded_closedBall (x := (0:V)) (r := C)).subset fun y hy => ?_
  rw [mem_closedBall_zero_iff]
  have hy' : R (B⁻¹ *ᵥ y) < 1 := hy
  have := h (B⁻¹ *ᵥ y)
  rw [mulVec_mulVec, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), one_mulVec] at this
  calc ‖y‖ ≤ R y := norm_le_R y
    _ ≤ C * R (B⁻¹ *ᵥ y) := this
    _ ≤ C * 1 := by gcongr
    _ = C := mul_one C

theorem EB_slab {B : Mat} (hB : B.det ≠ 0) (x : V) (o : V) (n : ℕ) :
    ∫ y in EB B, (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2)) = |B.det| * (Real.pi *
      ∫ s, cut s * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ x - R (Bᵀ *ᵥ o)*s)^2)))) := by
  have h1 := mat_int hB ((EB B).indicator fun y => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2)))
  have hm : MeasurableSet {v : V | R v < 1} := measurableSet_lt R_meas measurable_const
  have h2 := ball_dir (g := fun s => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ x - s)^2))) (by fun_prop) (Bᵀ *ᵥ o)
  rw [cut_Icc (fun s => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ x - R (Bᵀ *ᵥ o)*s)^2)))] at h2
  rw [← h2, ← integral_indicator (EB_open B).measurableSet, ← integral_indicator hm]
  have h3 : 0 < |B.det| := abs_pos.mpr hB
  have e : ∀ v : V, (EB B).indicator (fun y => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2))) (B *ᵥ v) =
      {v : V | R v < 1}.indicator (fun v => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ x - (Bᵀ *ᵥ o) ⬝ᵥ v)^2))) v := by
    intro v
    have hd : o ⬝ᵥ (x - B *ᵥ v) = o ⬝ᵥ x - (Bᵀ *ᵥ o) ⬝ᵥ v := by
      rw [dotProduct_sub, dotProduct_mulVec, ← mulVec_transpose]
    by_cases hv : R v < 1
    · rw [indicator_of_mem ((EB_mem hB v).mpr hv), indicator_of_mem (show v ∈ {v : V | R v < 1} from hv), hd]
    · rw [indicator_of_notMem (fun h => hv ((EB_mem hB v).mp h)), indicator_of_notMem (show v ∉ {v : V | R v < 1} from hv)]
  simp only [e] at h1
  rw [h1]; field_simp

theorem ell_formula {δ : ℝ} (hδ : 0 ≤ δ) {B : Mat} (hB : B.det ≠ 0) (x : V) :
    conv (chi (EB B)) (kap δ) x =
      |B.det|/(4*Real.pi) * ∫ o : V, wt δ o * (1/R (Bᵀ *ᵥ o) * cut (o ⬝ᵥ x/R (Bᵀ *ᵥ o))) := by
  have hp := Real.pi_pos
  have hE := (EB_open B).measurableSet
  have hb := EB_bdd hB
  have hρ := chi_density hE hb
  have hBt : (Bᵀ).det ≠ 0 := by rwa [det_transpose]
  obtain ⟨c, hc, hl⟩ := mat_lower hBt
  have hRpos : ∀ o : V, o ≠ 0 → 0 < R (Bᵀ *ᵥ o) := fun o h0 =>
    lt_of_lt_of_le (mul_pos hc (Pole.rpos h0)) (hl o)
  let J : ℕ → V → ℝ := fun n z => (n:ℝ) * ∫ o : V, wt δ o * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ z)^2))
  have hswE : ∀ (k : V → ℝ), conv (chi (EB B)) k x = ∫ y in EB B, k (x - y) := by
    intro k; rw [← chi_int hE]; unfold Pole.conv; congr 1; ext y; ring
  have hne : ∀ᵐ y : V, x - y ≠ 0 := by
    filter_upwards [(volume : Measure V).ae_ne x] with y hy using sub_ne_zero.mpr (Ne.symm hy)
  have hwi : Integrable (wt δ) := by
    refine Integrable.mono' ((Ga_int (t := 1/2) (by norm_num)).1.const_mul (1+4*δ)) (wt_cont δ).aestronglyMeasurable
      (Eventually.of_forall fun o => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (wt_nonneg hδ o)]; exact wt_le hδ o
  have hFc : ∀ n : ℕ, Continuous (Function.uncurry fun (y o : V) => wt δ o * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2)))) := by
    intro n; unfold Function.uncurry dotProduct; have := wt_cont δ; fun_prop
  have hfin : volume (EB B) ≠ ⊤ := hb.measure_lt_top.ne
  have hFi : ∀ n : ℕ, Integrable (Function.uncurry fun (y o : V) => wt δ o * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2))))
      ((volume.restrict (EB B)).prod volume) := by
    intro n
    have hone : Integrable (fun _ : V => (n:ℝ)) (volume.restrict (EB B)) := integrableOn_const hfin
    refine Integrable.mono' (hone.mul_prod hwi) (hFc n).aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [Function.uncurry]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ _), abs_of_nonneg (by positivity), mul_comm]
    apply mul_le_mul_of_nonneg_right _ (wt_nonneg hδ _)
    apply mul_le_of_le_one_right n.cast_nonneg
    apply Real.exp_le_one_iff.mpr
    have : 0 ≤ (n:ℝ)^2*(q.2 ⬝ᵥ (x - q.1))^2 := by positivity
    linarith
  -- left limit
  have hJ : ∀ n y, J n (x - y) = ∫ o, wt δ o * ((n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2))) := by
    intro n y; simp only [J]; rw [← integral_const_mul]; congr 1; ext o; ring
  have l1 : Tendsto (fun n => ∫ y in EB B, J n (x - y)) atTop (𝓝 (∫ y in EB B, GI*(4*Real.pi)*kap δ (x - y))) := by
    apply tendsto_integral_of_dominated_convergence (fun y => GI*(1+δ)*(1/R (x - y)))
    · intro n; simp only [hJ]; exact (hFi n).integral_prod_left.aestronglyMeasurable
    · apply Integrable.const_mul
      have := Pole.absolute hρ invR_LI x
      have h2 := this.integrableOn (s := EB B)
      refine (integrableOn_congr_fun (fun y hy => ?_) hE).mp h2
      simp [chi, hy]
    · intro n
      filter_upwards [ae_restrict_of_ae hne] with y hy
      rw [Real.norm_eq_abs]; exact plane_bound hδ hy n
    · filter_upwards [ae_restrict_of_ae hne] with y hy using plane_lim δ hy
  -- right limit
  let Sn : ℕ → V → ℝ := fun n o => ∫ y in EB B, (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2))
  have hsw : ∀ n, ∫ y in EB B, J n (x - y) = ∫ o, wt δ o * Sn n o := by
    intro n
    simp only [hJ]
    rw [integral_integral_swap (hFi n)]
    congr 1; ext o; exact integral_const_mul _ _
  have hRm : Measurable fun o : V => R (Bᵀ *ᵥ o) :=
    (Pole.Rc.comp (by unfold mulVec dotProduct; fun_prop)).measurable
  have l2 : Tendsto (fun n => ∫ o, wt δ o * Sn n o) atTop
      (𝓝 (∫ o, wt δ o * (|B.det| * (Real.pi * (Real.sqrt Real.pi/R (Bᵀ *ᵥ o) * cut (o ⬝ᵥ x/R (Bᵀ *ᵥ o))))))) := by
    have hbint : Integrable fun o => wt δ o * ((|B.det| * (Real.pi * Real.sqrt Real.pi)) * (1/R (Bᵀ *ᵥ o))) := by
      refine wt_int hδ hB (C := |B.det| * (Real.pi * Real.sqrt Real.pi)) ?_ (fun o => ?_)
      · exact ((hRm.const_div 1).const_mul _).aestronglyMeasurable
      · have := R_nonneg (Bᵀ *ᵥ o)
        rw [abs_of_nonneg (by positivity)]
    apply tendsto_integral_of_dominated_convergence _ _ hbint
    · intro n
      filter_upwards [(volume : Measure V).ae_ne 0] with o h0
      have hr := hRpos o h0
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ o)]
      apply mul_le_mul_of_nonneg_left _ (wt_nonneg hδ o)
      simp only [Sn]
      rw [EB_slab hB x, abs_mul, abs_abs, abs_mul, abs_of_pos hp]
      calc _ ≤ |B.det| * (Real.pi * (Real.sqrt Real.pi/R (Bᵀ *ᵥ o))) := by gcongr; exact line_bound hr n
        _ = _ := by ring
    · filter_upwards [(volume : Measure V).ae_ne 0] with o h0
      have hr := hRpos o h0
      simp only [Sn, EB_slab hB x]
      exact (((line_lim hr).const_mul _).const_mul _).const_mul _
    · intro n
      have := (hFi n).integral_prod_right.aestronglyMeasurable
      refine this.congr (Eventually.of_forall fun o => ?_)
      exact integral_const_mul (wt δ o) (fun y => (n:ℝ) * Real.exp (-((n:ℝ)^2*(o ⬝ᵥ (x - y))^2)))
  have h9 := tendsto_nhds_unique l1 ((l2).congr fun n => (hsw n).symm)
  rw [integral_const_mul, ← hswE] at h9
  have hG := GI_pos
  have e : ∀ o, wt δ o * (|B.det| * (Real.pi * (Real.sqrt Real.pi/R (Bᵀ *ᵥ o) * cut (o ⬝ᵥ x/R (Bᵀ *ᵥ o))))) =
      (|B.det| * GI) * (wt δ o * (1/R (Bᵀ *ᵥ o) * cut (o ⬝ᵥ x/R (Bᵀ *ᵥ o)))) := by
    intro o; rw [GI_sq]; ring
  simp only [e] at h9
  rw [integral_const_mul] at h9
  have h10 : GI * (4*Real.pi*conv (chi (EB B)) (kap δ) x) =
      GI * (|B.det| * ∫ o : V, wt δ o * (1/R (Bᵀ *ᵥ o) * cut (o ⬝ᵥ x/R (Bᵀ *ᵥ o)))) := by linarith
  have h11 := mul_left_cancel₀ hG.ne' h10
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

end OpenRange
