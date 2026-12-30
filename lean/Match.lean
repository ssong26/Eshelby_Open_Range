import Step

/-! Step 3 of the proof of Theorem 1.2: a matched ellipsoid near a given ellipsoid.
    It is found as a local minimum of `Φ(G) + κ tr(A G)`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

def qf (Y : Mat) (η : V) : ℝ := η ⬝ᵥ (Y *ᵥ η)

theorem qf_add (Y X : Mat) (η : V) : qf (Y + X) η = qf Y η + qf X η := by
  unfold qf; rw [add_mulVec, dotProduct_add]
theorem qf_smul (t : ℝ) (X : Mat) (η : V) : qf (t • X) η = t * qf X η := by
  unfold qf; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
theorem qf_scale (t : ℝ) (X : Mat) (η : V) : qf X (t • η) = t^2 * qf X η := by
  unfold qf; rw [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
theorem qf_cont (Y : Mat) : Continuous (qf Y) := by unfold qf mulVec dotProduct; fun_prop
theorem qf_contY (η : V) : Continuous fun Y : Mat => qf Y η := by unfold qf mulVec dotProduct; fun_prop

theorem qf_bound {Y : Mat} {ρ : ℝ} (h : ∀ i j, |Y i j| ≤ ρ) (η : V) : |qf Y η| ≤ 3*ρ*(R η)^2 := by
  have hρ : 0 ≤ ρ := (abs_nonneg _).trans (h 0 0)
  have h1 : |qf Y η| ≤ ρ*(|η 0| + |η 1| + |η 2|)^2 := by
    have t : ∀ i j, |η i * (Y i j * η j)| ≤ ρ*(|η i| * |η j|) := fun i j => by
      rw [abs_mul, abs_mul]
      calc |η i| * (|Y i j| * |η j|) = |Y i j| * (|η i| * |η j|) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (h i j) (by positivity)
    have e : qf Y η = ∑ i, ∑ j, η i * (Y i j * η j) := by
      unfold qf mulVec dotProduct; simp only [Finset.mul_sum]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => t i j)).trans (le_of_eq ?_)
    simp only [Fin.sum_univ_three]; ring
  have h2 : (|η 0| + |η 1| + |η 2|)^2 ≤ 3*(R η)^2 := by
    rw [R_sq, ← sq_abs (η 0), ← sq_abs (η 1), ← sq_abs (η 2)]
    nlinarith [sq_nonneg (|η 0| - |η 1|), sq_nonneg (|η 0| - |η 2|), sq_nonneg (|η 1| - |η 2|)]
  calc |qf Y η| ≤ ρ*(3*(R η)^2) := h1.trans (by gcongr)
    _ = _ := by ring

/-! ### one-variable inequalities -/
theorem exp_up {r q : ℝ} (hr : 0 < r) (h : |q| ≤ 1/2*r^2) :
    1/Real.sqrt (r^2 + q) ≤ 1/r - q/(2*r^3) + q^2/r^5 := by
  obtain ⟨u, rfl⟩ : ∃ u, q = r^2*u := ⟨q/r^2, by field_simp⟩
  have hu : |u| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (by positivity)] at h
    have : 0 < r^2 := by positivity
    nlinarith
  have hu' := abs_le.mp hu
  have h1 : 0 < 1 + u := by linarith
  have e1 : Real.sqrt (r^2 + r^2*u) = r*Real.sqrt (1+u) := by
    rw [show r^2 + r^2*u = r^2*(1+u) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have e2 : 1/r - r^2*u/(2*r^3) + (r^2*u)^2/r^5 = 1/r*(1 - u/2 + u^2) := by field_simp
  rw [e1, e2, one_div, mul_inv, ← one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : 0 < Real.sqrt (1+u) := Real.sqrt_pos.mpr h1
  have h3 : 0 < 1 - u/2 + u^2 := by nlinarith
  rw [inv_le_iff_one_le_mul₀ h2]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt h1.le]
  have : (1 - u/2 + u^2)^2*(1+u) = 1 + u^2*(5/4 + 5/4*u + u^3) := by ring
  rw [this, one_pow]
  have h4 : 0 ≤ 5/4 + 5/4*u + u^3 := by
    have : -(1/8) ≤ u^3 := by nlinarith [sq_nonneg u, sq_nonneg (u - 1/2), sq_nonneg (u+1/2)]
    linarith
  nlinarith [mul_nonneg (sq_nonneg u) h4]

theorem exp_lo {r q : ℝ} (hr : 0 < r) (h : |q| ≤ 1/2*r^2) :
    1/r - q/(2*r^3) + 1/8*(q^2/r^5) ≤ 1/Real.sqrt (r^2 + q) := by
  obtain ⟨u, rfl⟩ : ∃ u, q = r^2*u := ⟨q/r^2, by field_simp⟩
  have hu : |u| ≤ 1/2 := by
    rw [abs_mul, abs_of_pos (by positivity)] at h
    have : 0 < r^2 := by positivity
    nlinarith
  have hu' := abs_le.mp hu
  have h1 : 0 < 1 + u := by linarith
  have e1 : Real.sqrt (r^2 + r^2*u) = r*Real.sqrt (1+u) := by
    rw [show r^2 + r^2*u = r^2*(1+u) by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hr.le]
  have e2 : 1/r - r^2*u/(2*r^3) + 1/8*((r^2*u)^2/r^5) = 1/r*(1 - u/2 + u^2/8) := by field_simp
  rw [e1, e2, one_div (r*Real.sqrt (1+u)), mul_inv, ← one_div]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : 0 < Real.sqrt (1+u) := Real.sqrt_pos.mpr h1
  have h3 : 0 < 1 - u/2 + u^2/8 := by nlinarith
  rw [le_inv_comm₀ h3 h2]
  rw [inv_eq_one_div, le_div_iff₀ h3]
  apply le_of_sq_le_sq _ (by norm_num)
  rw [mul_pow, Real.sq_sqrt h1.le]
  have : (1+u)*(1 - u/2 + u^2/8)^2 = 1 - u^2*(1/2 - 3/8*u + 7/64*u^2 - u^3/64) := by ring
  rw [this, one_pow]
  have h4 : 0 ≤ 1/2 - 3/8*u + 7/64*u^2 - u^3/64 := by
    have : u^3 ≤ 1/8 := by nlinarith [sq_nonneg u, sq_nonneg (u - 1/2), sq_nonneg (u+1/2)]
    nlinarith [sq_nonneg u]
  nlinarith [mul_nonneg (sq_nonneg u) h4]

/-! ### lower bounds for the weighted integrals -/
theorem Nrm.dne {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) : B.det ≠ 0 := by
  have hp := Real.pi_pos
  intro h; have := hN.det; rw [h, abs_zero] at this
  have : 0 < 3/(4*Real.pi) := by positivity
  linarith

theorem vol_pre {A : Mat} (hA : A.det ≠ 0) {S : Set V} (hS : MeasurableSet S) :
    volume ((fun v => A *ᵥ v) ⁻¹' S) = ENNReal.ofReal |A.det⁻¹| * volume S := by
  have e2 := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have hm : Measurable (Matrix.toLin' A) := (LinearMap.continuous_of_finiteDimensional _).measurable
  have := congrArg (fun μ => μ S) e2
  simp only [Measure.smul_apply, smul_eq_mul] at this
  rw [Measure.map_apply hm hS] at this
  rw [← this]; congr 1

theorem low_abs {f : V → ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hs : ∀ z : V, ∀ t : ℝ, 0 < t → f (t • z) = t⁻¹ * f z)
    {κ : ℝ} {S : Set V} (hSm : MeasurableSet S) (hS : ENNReal.ofReal (1/200) ≤ volume ({v : V | R v < 1} \ S))
    (hκ : 0 ≤ κ) (hb : ∀ v, R v < 1 → v ∉ S → κ ≤ f v)
    {δ : ℝ} (hδ : 0 ≤ δ) {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) (hint : Integrable fun o => wt δ o * f (Bᵀ *ᵥ o)) :
    s^2*(Real.exp (-1)*κ/200) ≤ ∫ o : V, wt δ o * f (Bᵀ *ᵥ o) := by
  have hp := Real.pi_pos
  have hsp := hN.spos
  have hdt : (Bᵀ).det ≠ 0 := by rw [det_transpose]; exact hN.dne
  let N := {v : V | R v < 1} \ S
  have hNm : MeasurableSet N := (measurableSet_lt R_meas measurable_const).diff hSm
  let C : Mat := s⁻¹ • Bᵀ
  have hCd : C.det = s⁻¹^3 * (Bᵀ).det := by simp only [C, det_smul, Fintype.card_fin]
  have hC : C.det ≠ 0 := by rw [hCd]; exact mul_ne_zero (by positivity) hdt
  let W : Set V := (fun v => C *ᵥ v) ⁻¹' N
  have hWm : MeasurableSet W := (show Measurable fun v : V => C *ᵥ v from
    (show Continuous fun v : V => C *ᵥ v by unfold mulVec dotProduct; fun_prop).measurable) hNm
  have hWv : volume W = ENNReal.ofReal |C.det⁻¹| * volume N := vol_pre hC hNm
  have hCa : |C.det⁻¹| = s^3*(4*Real.pi/3) := by
    rw [hCd, abs_inv, abs_mul, det_transpose, hN.det, abs_of_pos (by positivity)]; field_simp
  have hNf : volume N ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono sdiff_subset)
    rw [unit_ball_vol]; exact ENNReal.ofReal_ne_top
  have hWf : volume W ≠ ⊤ := by rw [hWv]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hNf
  have hWl : s^3/200 ≤ volume.real W := by
    have h1 : ENNReal.ofReal (s^3/200) ≤ volume W := by
      rw [hWv, hCa]
      calc ENNReal.ofReal (s^3/200) ≤ ENNReal.ofReal (s^3*(4*Real.pi/3)) * ENNReal.ofReal (1/200) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            have := Real.pi_gt_three
            have : 0 < s^3 := by positivity
            nlinarith
        _ ≤ _ := by gcongr
    exact (ENNReal.ofReal_le_iff_le_toReal hWf).mp h1
  have hpt : ∀ o ∈ W, Real.exp (-1)*(κ/s) ≤ wt δ o * f (Bᵀ *ᵥ o) := by
    intro o ho
    have hoN : C *ᵥ o ∈ N := ho
    have e1 : Bᵀ *ᵥ o = s • (C *ᵥ o) := by
      simp only [C]; rw [smul_mulVec, smul_smul, mul_inv_cancel₀ hsp.ne', one_smul]
    have h1 : R (C *ᵥ o) < 1 := hoN.1
    have h2 : R o ≤ 1 := by
      have := hN.lo o
      rw [e1, R_smul _ _ hsp] at this
      have := le_of_mul_le_mul_left this hsp
      linarith
    have h3 : Real.exp (-1) ≤ wt δ o := by
      have a1 : Real.exp (-1) ≤ Ga 1 o := by
        unfold Ga; apply Real.exp_le_exp.mpr
        rw [sq_eq]; have := R_nonneg o; nlinarith
      have : 0 ≤ 2*δ*(o 2)^2 := by positivity
      have g := Ga_pos 1 o
      unfold wt; nlinarith
    rw [e1, hs _ _ hsp]
    calc Real.exp (-1)*(κ/s) = Real.exp (-1)*(s⁻¹*κ) := by rw [div_eq_inv_mul]
      _ ≤ _ := by
        have := hb _ h1 hoN.2
        have := Real.exp_pos (-1)
        gcongr
        exact wt_nonneg hδ o
  calc s^2*(Real.exp (-1)*κ/200) = (s^3/200)*(Real.exp (-1)*(κ/s)) := by field_simp
    _ ≤ volume.real W * (Real.exp (-1)*(κ/s)) := by gcongr
    _ = ∫ o in W, Real.exp (-1)*(κ/s) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ o in W, wt δ o * f (Bᵀ *ᵥ o) :=
        setIntegral_mono_on (integrableOn_const hWf) hint.integrableOn hWm hpt
    _ ≤ _ := setIntegral_le_integral hint (Eventually.of_forall fun o => mul_nonneg (wt_nonneg hδ o) (h0 _))

/-- the set where a quadratic form is small does not fill the ball -/
theorem qf_big {Y : Mat} (hY : Yᵀ = Y) {i j : Fin 3} (h : Y i j ≠ 0) :
    ENNReal.ofReal (1/200) ≤ volume ({v : V | R v < 1} \ {v : V | |qf Y v| ≤ |Y i j|/500}) := by
  by_contra hh
  have h1 := (quad_small hY (β := 0) (p0 := 0) (ε := |Y i j|/500) (S := {v : V | |qf Y v| ≤ |Y i j|/500})
    (not_le.mp hh).le (fun v hv _ => by
      have e : quad Y 0 0 v = qf Y v := by unfold quad qf; rw [zero_dotProduct]; ring
      rw [e]; exact hv)).1 i j
  have : 0 < |Y i j| := abs_pos.mpr h
  linarith

def Q1 (Y : Mat) (η : V) : ℝ := |qf Y η|/(R η)^3
def Q2 (Y : Mat) (η : V) : ℝ := (qf Y η)^2/(R η)^5

theorem Q1_meas (Y : Mat) : Measurable (Q1 Y) :=
  ((qf_cont Y).abs.measurable).div (R_meas.pow_const 3)
theorem Q2_meas (Y : Mat) : Measurable (Q2 Y) :=
  (((qf_cont Y).pow 2).measurable).div (R_meas.pow_const 5)

theorem Q1_le {Y : Mat} {ρ : ℝ} (h : ∀ i j, |Y i j| ≤ ρ) (η : V) : Q1 Y η ≤ 3*ρ*(1/R η) := by
  rcases (R_nonneg η).eq_or_lt with h0 | h0
  · unfold Q1; rw [← h0]; simp
  · unfold Q1; rw [div_le_iff₀ (by positivity)]
    refine (qf_bound h η).trans (le_of_eq (by field_simp))
theorem Q2_le {Y : Mat} {ρ : ℝ} (h : ∀ i j, |Y i j| ≤ ρ) (η : V) : Q2 Y η ≤ 9*ρ^2*(1/R η) := by
  rcases (R_nonneg η).eq_or_lt with h0 | h0
  · unfold Q2; rw [← h0]; simp
  · unfold Q2; rw [div_le_iff₀ (by positivity)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (qf_bound h η) 2
    rw [sq_abs] at h1
    refine h1.trans (le_of_eq (by field_simp; ring))

theorem ent (Y : Mat) : ∃ ρ, ∀ i j, |Y i j| ≤ ρ :=
  ⟨∑ i, ∑ j, |Y i j|, fun i j => (Finset.single_le_sum (f := fun j => |Y i j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, |Y i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))⟩

section
variable {δ : ℝ} (hδ : 0 ≤ δ) {G B : Mat} {s a : ℝ} (hN : Nrm G B s a)
include hδ hN

theorem f_int {f : V → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ η, |f η| ≤ C*(1/R η)) :
    Integrable fun o => wt δ o * f (Bᵀ *ᵥ o) :=
  hs_int hδ hN.pd (hf.comp (show Continuous fun v : V => Bᵀ *ᵥ v by unfold mulVec dotProduct; fun_prop).measurable)
    (C := C) fun o => by rw [hN.hh]; exact hC _

theorem Q1_int (Y : Mat) : Integrable fun o => wt δ o * Q1 Y (Bᵀ *ᵥ o) := by
  obtain ⟨ρ, hρ⟩ := ent Y
  exact f_int hδ hN (Q1_meas Y) (C := 3*ρ) fun η => by
    rw [abs_of_nonneg (show 0 ≤ Q1 Y η from div_nonneg (abs_nonneg _) (pow_nonneg (R_nonneg _) _))]; exact Q1_le hρ η
theorem Q2_int (Y : Mat) : Integrable fun o => wt δ o * Q2 Y (Bᵀ *ᵥ o) := by
  obtain ⟨ρ, hρ⟩ := ent Y
  exact f_int hδ hN (Q2_meas Y) (C := 9*ρ^2) fun η => by
    rw [abs_of_nonneg (show 0 ≤ Q2 Y η from div_nonneg (sq_nonneg _) (pow_nonneg (R_nonneg _) _))]; exact Q2_le hρ η

theorem Q1_low {Y : Mat} (hY : Yᵀ = Y) (i j : Fin 3) :
    s^2*(Real.exp (-1)/100000)*|Y i j| ≤ ∫ o : V, wt δ o * Q1 Y (Bᵀ *ᵥ o) := by
  have n0 : ∀ z, 0 ≤ Q1 Y z := fun z => div_nonneg (abs_nonneg _) (pow_nonneg (R_nonneg _) _)
  rcases eq_or_ne (Y i j) 0 with h | h
  · rw [h, abs_zero, mul_zero]; exact integral_nonneg fun o => mul_nonneg (wt_nonneg hδ o) (n0 _)
  · refine le_trans (le_of_eq ?_) (low_abs n0 (fun z t ht => ?_)
      (isClosed_le (qf_cont Y).abs continuous_const).measurableSet (qf_big hY h) (κ := |Y i j|/500) (by positivity) (fun v hv hvS => ?_) hδ hN (Q1_int hδ hN Y))
    · ring
    · unfold Q1; rw [qf_scale, R_smul _ _ ht, abs_mul, abs_of_pos (by positivity)]
      rcases (R_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · field_simp
    · have h1 : |Y i j|/500 < |qf Y v| := not_le.mp hvS
      have h2 : 0 < R v := by
        rcases (R_nonneg v).eq_or_lt with h0 | h0
        · have h5 := qf_bound (ent Y).choose_spec v
          rw [← h0] at h5; have h6 : 0 < |Y i j| := abs_pos.mpr h
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h5; linarith
        · exact h0
      unfold Q1; rw [le_div_iff₀ (by positivity)]
      have h3 : (R v)^3 ≤ 1 := pow_le_one₀ h2.le hv.le
      have : 0 < |Y i j| := abs_pos.mpr h
      nlinarith

theorem Q2_low {Y : Mat} (hY : Yᵀ = Y) (i j : Fin 3) :
    s^2*(Real.exp (-1)/50000000)*|Y i j|^2 ≤ ∫ o : V, wt δ o * Q2 Y (Bᵀ *ᵥ o) := by
  have n0 : ∀ z, 0 ≤ Q2 Y z := fun z => div_nonneg (sq_nonneg _) (pow_nonneg (R_nonneg _) _)
  rcases eq_or_ne (Y i j) 0 with h | h
  · rw [h, abs_zero]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    exact integral_nonneg fun o => mul_nonneg (wt_nonneg hδ o) (n0 _)
  · refine le_trans (le_of_eq ?_) (low_abs n0 (fun z t ht => ?_)
      (isClosed_le (qf_cont Y).abs continuous_const).measurableSet (qf_big hY h) (κ := (|Y i j|/500)^2) (by positivity) (fun v hv hvS => ?_) hδ hN (Q2_int hδ hN Y))
    · ring
    · unfold Q2; rw [qf_scale, R_smul _ _ ht]
      rcases (R_nonneg z).eq_or_lt with h0 | h0
      · rw [← h0]; simp
      · field_simp
    · have h1 : |Y i j|/500 < |qf Y v| := not_le.mp hvS
      have h2 : 0 < R v := by
        rcases (R_nonneg v).eq_or_lt with h0 | h0
        · have h5 := qf_bound (ent Y).choose_spec v
          rw [← h0] at h5; have h6 : 0 < |Y i j| := abs_pos.mpr h
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] at h5; linarith
        · exact h0
      unfold Q2; rw [le_div_iff₀ (by positivity)]
      have h3 : (R v)^5 ≤ 1 := pow_le_one₀ h2.le hv.le
      have h4 : (|Y i j|/500)^2 ≤ (qf Y v)^2 := by rw [← sq_abs (qf Y v)]; gcongr
      have : 0 ≤ (|Y i j|/500)^2 := by positivity
      nlinarith
end

end OpenRange
