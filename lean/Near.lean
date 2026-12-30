import Crit

/-! Step 3 of the proof of Theorem 1.2, assembled: a matched ellipsoid near a given one. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem hs_smul {l : ℝ} (hl : 0 < l) (G : Mat) (o : V) : hs (l • G) o = Real.sqrt l * hs G o := by
  unfold hs; rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Real.sqrt_mul hl.le]

theorem sqrt_det_smul {l : ℝ} (hl : 0 < l) {G : Mat} : Real.sqrt (l • G).det = Real.sqrt l^3 * Real.sqrt G.det := by
  rw [det_smul, Fintype.card_fin, Real.sqrt_mul (by positivity)]
  congr 1
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have : (Real.sqrt l^2)^3 = l^3 := by rw [Real.sq_sqrt hl.le]
  linarith [this, show (Real.sqrt l^2)^3 = Real.sqrt l^3*Real.sqrt l^3 by ring]

theorem tau_smul {l : ℝ} (hl : 0 < l) (δ : ℝ) (G : Mat) : tau δ (l • G) = l * tau δ G := by
  have hs0 : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  unfold tau Phi
  have : ∀ o : V, wt δ o * (1/hs (l • G) o) = (Real.sqrt l)⁻¹ * (wt δ o * (1/hs G o)) := fun o => by
    rw [hs_smul hl, one_div, mul_inv, one_div]; ring
  simp only [this]
  rw [integral_const_mul, sqrt_det_smul hl]
  generalize (∫ o : V, wt δ o * (1/hs G o)) = I
  have : Real.sqrt l^3 = l*Real.sqrt l := by nth_rewrite 2 [← Real.sq_sqrt hl.le]; ring
  rw [this]; field_simp

theorem PP_smul {l : ℝ} (hl : 0 < l) (δ : ℝ) (G : Mat) : PP δ (l • G) = PP δ G := by
  have hs0 : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  ext i j
  unfold PP; simp only [of_apply]
  have : ∀ o : V, wt δ o * (o i * o j/(hs (l • G) o)^3) = (Real.sqrt l^3)⁻¹ * (wt δ o * (o i * o j/(hs G o)^3)) := fun o => by
    rw [hs_smul hl, mul_pow, div_mul_eq_div_div, div_right_comm]; ring
  simp only [this]
  rw [integral_const_mul, sqrt_det_smul hl]
  field_simp

theorem PP_symm (δ : ℝ) (G : Mat) : (PP δ G)ᵀ = PP δ G := by
  ext i j; simp only [transpose_apply, PP, of_apply, mul_comm]

theorem sym_ext {A P : Mat} (hA : Aᵀ = A) (hP : Pᵀ = P) (h : ∀ x : V, x ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (P *ᵥ x)) : A = P := by
  have a : ∀ i j, A j i = A i j := fun i j => congrFun (congrFun hA i) j
  have p : ∀ i j, P j i = P i j := fun i j => congrFun (congrFun hP i) j
  have h1 := h ![1,0,0]; have h2 := h ![0,1,0]; have h3 := h ![0,0,1]
  have h4 := h ![1,1,0]; have h5 := h ![1,0,1]; have h6 := h ![0,1,1]
  simp [dotProduct, mulVec, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6
  have := a 0 1; have := a 0 2; have := a 1 2; have := p 0 1; have := p 0 2; have := p 1 2
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> linarith

theorem Phi_low {δ : ℝ} (hδ : 0 ≤ δ) {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) : 4*Real.exp (-1)/a ≤ Phi δ G := by
  have ha : 0 < a := by linarith [hN.a1]
  let S := {v : V | R v < 1} \ {0}
  have hSm : MeasurableSet S := (measurableSet_lt R_meas measurable_const).diff (measurableSet_singleton _)
  have hSv : volume S = ENNReal.ofReal (4*Real.pi/3) := by
    rw [measure_sdiff_null (measure_singleton _), unit_ball_vol]
  have hf : volume S ≠ ⊤ := by rw [hSv]; exact ENNReal.ofReal_ne_top
  have i1 := Phi_int hδ hN.pd
  have h : ∀ o ∈ S, Real.exp (-1)*(1/a) ≤ wt δ o * (1/hs G o) := by
    intro o ho
    have h1 : R o < 1 := ho.1
    have h0 : 0 < R o := Pole.rpos ho.2
    have h2 : 0 < hs G o := hs_pos hN.pd ho.2
    have h3 : hs G o ≤ a := by rw [hN.hh]; exact (hN.hi o).trans (by nlinarith)
    have a1 : Real.exp (-1) ≤ Ga 1 o := by
      unfold Ga; apply Real.exp_le_exp.mpr; rw [sq_eq]; nlinarith
    have a2 : Ga 1 o ≤ wt δ o := by
      have : 0 ≤ 2*δ*(o 2)^2 := by positivity
      have := Ga_pos 1 o
      unfold wt; nlinarith
    exact mul_le_mul (a1.trans a2) (one_div_le_one_div_of_le h2 h3) (by positivity) (wt_nonneg hδ o)
  calc 4*Real.exp (-1)/a ≤ (4*Real.pi/3)*(Real.exp (-1)*(1/a)) := by
        have := Real.pi_gt_three
        have : 0 < Real.exp (-1)*(1/a) := by positivity
        calc _ = 4*(Real.exp (-1)*(1/a)) := by ring
          _ ≤ _ := by gcongr; linarith
    _ = volume.real S * (Real.exp (-1)*(1/a)) := by
        rw [Measure.real, hSv, ENNReal.toReal_ofReal (by positivity)]
    _ = ∫ o in S, Real.exp (-1)*(1/a) := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ o in S, wt δ o * (1/hs G o) := setIntegral_mono_on (integrableOn_const hf) i1.integrableOn hSm h
    _ ≤ _ := setIntegral_le_integral i1 (Eventually.of_forall fun o =>
        mul_nonneg (wt_nonneg hδ o) (one_div_nonneg.mpr (Real.sqrt_nonneg _)))

theorem Phi_two {δ : ℝ} (hδ : 0 ≤ δ) {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) {ρ : ℝ} (hρ : ρ ≤ 1/6)
    {Y : Mat} (hY : Y ∈ KK ρ) : (1 - 3*ρ)*Phi δ G ≤ Phi δ (GY B Y) ∧ Phi δ (GY B Y) ≤ (1 + 3*ρ)*Phi δ G := by
  have i1 := Phi_int hδ hN.pd
  have i4 := Phi_int hδ (GY_pd hN hρ hY)
  have hρ0 : 0 ≤ ρ := (abs_nonneg _).trans (hY.2 0 0)
  have key : ∀ o : V, o ≠ 0 → (1 - 3*ρ)*(1/hs G o) ≤ 1/hs (GY B Y) o ∧ 1/hs (GY B Y) o ≤ (1+3*ρ)*(1/hs G o) := by
    intro o ho
    have h2 : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
    have h3 := KK_half hρ hY (Bᵀ *ᵥ o)
    have b := qf_bound hY.2 (Bᵀ *ᵥ o)
    have l := exp_lo h2 h3
    have u := exp_up h2 h3
    rw [GY_hs, hN.hh]
    obtain ⟨t, ht⟩ : ∃ t, qf Y (Bᵀ *ᵥ o) = (R (Bᵀ *ᵥ o))^2*t := ⟨qf Y (Bᵀ *ᵥ o)/(R (Bᵀ *ᵥ o))^2, by field_simp⟩
    rw [ht] at b l u ⊢
    have hb : |t| ≤ 3*ρ := by
      rw [abs_mul, abs_of_pos (by positivity)] at b
      have : 0 < (R (Bᵀ *ᵥ o))^2 := by positivity
      nlinarith
    have hb' := abs_le.mp hb
    generalize R (Bᵀ *ᵥ o) = r at *
    have e1 : 1/r - r^2*t/(2*r^3) + 1/8*((r^2*t)^2/r^5) = (1 - t/2 + t^2/8)*(1/r) := by field_simp
    have e2 : 1/r - r^2*t/(2*r^3) + (r^2*t)^2/r^5 = (1 - t/2 + t^2)*(1/r) := by field_simp
    rw [e1] at l; rw [e2] at u
    have hr : 0 < 1/r := by positivity
    have ht2 : t^2 ≤ 1/2*(3*ρ) := by
      have : t^2 ≤ (3*ρ)^2 := by rw [← sq_abs]; gcongr
      nlinarith
    refine ⟨(mul_le_mul_of_nonneg_right ?_ hr.le).trans l, u.trans (mul_le_mul_of_nonneg_right ?_ hr.le)⟩
    · nlinarith [sq_nonneg t]
    · linarith
  unfold Phi at *
  rw [← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono_ae (i1.const_mul _) i4 ?_
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have := mul_le_mul_of_nonneg_left (key o ho).1 (wt_nonneg hδ o)
    linarith
  · refine integral_mono_ae i4 (i1.const_mul _) ?_
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have := mul_le_mul_of_nonneg_left (key o ho).2 (wt_nonneg hδ o)
    linarith

theorem det_low {Y : Mat} (h : ∀ i j, |Y i j| ≤ 1/12) : 1/4 ≤ (1 + Y).det := by
  have b := fun i j => abs_le.mp (h i j)
  have pr : ∀ i j k l, |Y i j * Y k l| ≤ 1/144 := fun i j k l => by
    rw [abs_mul]; calc _ ≤ 1/12*(1/12:ℝ) := mul_le_mul (h i j) (h k l) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have tr : ∀ i j k l m n, |Y i j * Y k l * Y m n| ≤ 1/1728 := fun i j k l m n => by
    rw [abs_mul]; calc _ ≤ 1/144*(1/12:ℝ) := mul_le_mul (pr i j k l) (h m n) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  rw [det_fin_three]
  simp only [Matrix.add_apply, one_apply_eq, ne_eq, Fin.isValue]
  have o1 : (1:Mat) 0 1 = 0 := rfl
  have o2 : (1:Mat) 0 2 = 0 := rfl
  have o3 : (1:Mat) 1 0 = 0 := rfl
  have o4 : (1:Mat) 1 2 = 0 := rfl
  have o5 : (1:Mat) 2 0 = 0 := rfl
  have o6 : (1:Mat) 2 1 = 0 := rfl
  rw [o1, o2, o3, o4, o5, o6]
  have := (b 0 0).1; have := (b 1 1).1; have := (b 2 2).1
  have p := fun i j k l => abs_le.mp (pr i j k l)
  have t := fun i j k l m n => abs_le.mp (tr i j k l m n)
  have := (p 0 0 1 1).1; have := (p 0 0 2 2).1; have := (p 1 1 2 2).1
  have := (p 0 1 1 0).2; have := (p 0 2 2 0).2; have := (p 1 2 2 1).2
  have := (t 0 0 1 1 2 2).1; have := (t 0 0 1 2 2 1).2; have := (t 0 1 1 0 2 2).2
  have := (t 0 1 1 2 2 0).1; have := (t 0 2 1 0 2 1).1; have := (t 0 2 1 1 2 0).2
  nlinarith

theorem R_max {v : V} {t : ℝ} (h : ∀ i, |v i| ≤ t) : R v ≤ 2*t := by
  have ht : 0 ≤ t := (abs_nonneg _).trans (h 0)
  apply le_of_sq_le_sq _ (by positivity)
  rw [R_sq]
  have : ∀ i, (v i)^2 ≤ t^2 := fun i => by rw [← sq_abs]; have := h i; gcongr
  nlinarith [this 0, this 1, this 2]

theorem Nrm.hi' {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) (v : V) : R (B *ᵥ v) ≤ a*R v := by
  have h1 : (R (B *ᵥ v))^2 ≤ R v*(a*R (B *ᵥ v)) := by
    have e : (R (B *ᵥ v))^2 = v ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ v)) := by
      rw [← dot_self_R, dotProduct_mulVec v, vecMul_transpose]
    rw [e]
    have := dot_CS v (Bᵀ *ᵥ (B *ᵥ v))
    have h2 : v ⬝ᵥ (Bᵀ *ᵥ (B *ᵥ v)) ≤ R v * R (Bᵀ *ᵥ (B *ᵥ v)) := by
      apply abs_le_of_sq_le_sq' _ (mul_nonneg (R_nonneg _) (R_nonneg _)) |>.2
      rw [mul_pow]; exact this
    exact h2.trans (mul_le_mul_of_nonneg_left (hN.hi _) (R_nonneg _))
  rcases (R_nonneg (B *ᵥ v)).eq_or_lt with h | h
  · rw [← h]; have := R_nonneg v; have := hN.a1; positivity
  · nlinarith

theorem lam {T F M q w : ℝ} (hT0 : 0 < T) (hq0 : 0 < q) (hq1 : q ≤ 1/4) (hw0 : 0 < w) (hw1 : w ≤ 1/4)
    (hM1 : (1-q)*T ≤ M) (hM2 : M ≤ (1+q)*T) (hF1 : (1-w)*T ≤ F) (hF2 : F ≤ (1+w)*T) :
    0 < M/F ∧ M/F*F = M ∧ M/F*(1+w) ≤ 1+4*(q+w) ∧ 1-4*(q+w) ≤ M/F*(1-w) := by
  have hM0 : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) hT0) hM1
  have hF0 : 0 < F := lt_of_lt_of_le (mul_pos (by linarith) hT0) hF1
  have hl : 0 < M/F := by positivity
  have hlF : M/F*F = M := by field_simp
  generalize M/F = l at *
  have hl1 : l*(1-w) ≤ 1+q := by
    have : l*(1-w)*T ≤ (1+q)*T := by
      calc _ = l*((1-w)*T) := by ring
        _ ≤ l*F := by gcongr
        _ ≤ _ := by rw [hlF]; exact hM2
    exact le_of_mul_le_mul_right this hT0
  have hl2 : 1-q ≤ l*(1+w) := by
    have : (1-q)*T ≤ l*(1+w)*T := by
      calc _ ≤ l*F := by rw [hlF]; exact hM1
        _ ≤ l*((1+w)*T) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hT0
  refine ⟨hl, hlF, ?_, ?_⟩
  · have : (1-w)*(l*(1+w)) ≤ (1-w)*(1+4*(q+w)) := by
      have : (l*(1-w))*(1+w) ≤ (1+q)*(1+w) := by gcongr
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  · have : (1+w)*(1-4*(q+w)) ≤ (1+w)*(l*(1-w)) := by
      have : (1-q)*(1-w) ≤ (l*(1+w))*(1-w) := by
        apply mul_le_mul_of_nonneg_right hl2; linarith
      nlinarith
    exact le_of_mul_le_mul_left this (by linarith)

theorem quad_centre {A : Mat} {b x0 : V} (hA : Aᵀ = A) (hAx : A *ᵥ x0 = -(1/2:ℝ) • b) (e : ℝ) (x : V) :
    quad A b e x = (x-x0) ⬝ᵥ (A *ᵥ (x-x0)) - (x0 ⬝ᵥ (A *ᵥ x0) - e) := by
  have e2 : x0 ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ x0) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hA, dotProduct_comm]
  have e3 : b ⬝ᵥ x = -2*(x ⬝ᵥ (A *ᵥ x0)) := by
    rw [hAx, dotProduct_smul, smul_eq_mul, dotProduct_comm]; ring
  unfold quad
  rw [e3, mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct, e2]; ring

set_option maxHeartbeats 1600000 in
theorem step3 : ∃ K, 0 < K ∧ ∀ δ, 0 < δ → ∀ (G B : Mat) (s a : ℝ), Nrm G B s a → ∀ (A : Mat) (b : V) (e m : ℝ),
    Aᵀ = A → 0 < m → (∀ i j, |(Bᵀ * (A - PP δ G) * B) i j| ≤ m) → (∀ i, |(Bᵀ *ᵥ b) i| ≤ m) → |e + tau δ G| ≤ m →
    K*m ≤ s^2 → K*(m*a) ≤ 1 → ∃ (G' : Mat) (x0 : V) (θ : ℝ), 0 < θ ∧ G'.PosDef ∧
      (∀ x, quad A b e x = -(θ*(tau δ G' - (x - x0) ⬝ᵥ (PP δ G' *ᵥ (x - x0))))) ∧
      (∀ i j, |A i j| ≤ 2*(1+2*δ)) ∧
      (∀ o, (1 - K*(m*a + m/s^2))*(hs G o)^2 ≤ (hs G' o)^2 ∧ (hs G' o)^2 ≤ (1 + K*(m*a + m/s^2))*(hs G o)^2) ∧
      R x0 ≤ K*(a*(m/s^2)) := by
  have hp := Real.pi_pos
  have he := Real.exp_pos (-1)
  let κ := 8*Real.pi^2/3
  have hκ : 0 < κ := by positivity
  let κ0 := 3/(16*Real.pi^2)
  have hκ0 : 0 < κ0 := by positivity
  let K1 := 73*κ*50000000/Real.exp (-1)
  have hK1 : 0 < K1 := by positivity
  let c0 := κ0/2*(Real.exp (-1)/100000)
  have hc0 : 0 < c0 := by positivity
  let K2 := 3/(2*c0)
  have hK2 : 0 < K2 := by positivity
  let c1 := κ0*(4*Real.exp (-1))
  have hc1 : 0 < c1 := by positivity
  let K := 12*K1 + 2*K2 + 8/c1
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun δ hδ G B s a hN A b e m hA hm hM hb0 hτ hKs hKa => ?_⟩
  have hsp := hN.spos
  have ha : 0 < a := by linarith [hN.a1]
  let u := m/s^2
  have hu : 0 < u := by positivity
  have hmu : m = u*s^2 := by simp only [u]; field_simp
  have hu1 : K*u ≤ 1 := by
    have : K*u*s^2 ≤ 1*s^2 := by rw [mul_assoc, ← hmu, one_mul]; exact hKs
    exact le_of_mul_le_mul_right this (by positivity)
  have b1 : 12*K1*u ≤ 1 := by
    refine le_trans ?_ hu1; gcongr; simp only [K]
    have : 0 < 8/c1 := by positivity
    linarith
  have b2 : 2*K2*u ≤ 1 := by
    refine le_trans ?_ hu1; gcongr; simp only [K]
    have : 0 < 8/c1 := by positivity
    linarith
  have b3 : 8/c1*(m*a) ≤ 1 := by
    refine le_trans ?_ hKa; gcongr; simp only [K]; linarith
  let ρ := K1*u
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1/12 := by simp only [ρ]; linarith
  have hρ : ρ ≤ 1/6 := by linarith
  let N := Bᵀ * A * B
  have hNM : N - Bᵀ * PP δ G * B = Bᵀ * (A - PP δ G) * B := by
    simp only [N, Matrix.mul_sub, Matrix.sub_mul]
  obtain ⟨Y, hY, hcr⟩ := crit hδ.le hN (N := N) (m := m) hρ0 hρ (by rw [hNM]; exact hM) (by
    have : s^2*(Real.exp (-1)/50000000)*ρ = 73*κ*m := by
      rw [hmu]; simp only [ρ, K1]; field_simp
    rw [this]; change 72*κ*m < _; gcongr; norm_num)
  have hGY := GY_pd hN hρ hY
  set GG := GY B Y with hGG
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hN.dne
  -- the quadratic form of A
  have hdN : ∀ v : V, v ⬝ᵥ (N *ᵥ v) = (B *ᵥ v) ⬝ᵥ (A *ᵥ (B *ᵥ v)) := by
    intro v; simp only [N]; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  have hdB : ∀ o v : V, Bᵀ *ᵥ o ⬝ᵥ v = o ⬝ᵥ (B *ᵥ v) := by
    intro o v; rw [mulVec_transpose, ← dotProduct_mulVec]
  have hdY : 0 < Real.sqrt GG.det := Real.sqrt_pos.mpr hGY.det_pos
  let θ := 3/(4*Real.pi)/Real.sqrt GG.det
  have hθ : 0 < θ := by positivity
  have hAP : A = θ • PP δ GG := by
    refine sym_ext hA (by rw [transpose_smul, PP_symm]) fun x => ?_
    have hx : B *ᵥ (B⁻¹ *ᵥ x) = x := by rw [mulVec_mulVec, mul_nonsing_inv B hBu, one_mulVec]
    have := hcr (B⁻¹ *ᵥ x)
    rw [hdN] at this
    simp only [hdB, hx] at this
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, PP_dot hδ.le hGY]
    generalize (∫ o : V, wt δ o * ((o ⬝ᵥ x)^2/(hs GG o)^3)) = I at *
    have : x ⬝ᵥ (A *ᵥ x) = 3/(8*Real.pi^2)*(1/2*I) := by rw [← this]; field_simp
    rw [this]; simp only [θ]; field_simp; ring
  -- coercivity
  have hco : ∀ (v : V) i, c0*s^2*|v i|^2 ≤ v ⬝ᵥ (N *ᵥ v) := by
    intro v i
    have h1 := Q1_low hδ.le hN (Y := vecMulVec v v) (by ext i j; simp [vecMulVec_apply, mul_comm]) i i
    have h2 : ∫ o : V, wt δ o * Q1 (vecMulVec v v) (Bᵀ *ᵥ o) ≤ 2*∫ o : V, wt δ o * ((Bᵀ *ᵥ o ⬝ᵥ v)^2/(hs GG o)^3) := by
      rw [← integral_const_mul]
      have i1 := (pairP hδ.le hGY (B * vecMulVec v v * Bᵀ)).1
      simp only [qf_conj, qf_vv] at i1
      refine integral_mono_ae (Q1_int hδ.le hN _) (i1.const_mul 2) ?_
      filter_upwards [(volume : Measure V).ae_ne 0] with o ho
      have r1 : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
      have r2 : 0 < hs GG o := hs_pos hGY ho
      have r3 : hs GG o ≤ 5/4*R (Bᵀ *ᵥ o) := by
        rw [hGG, GY_hs]; apply Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        have := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).2
        nlinarith [sq_nonneg (R (Bᵀ *ᵥ o))]
      have r4 : (hs GG o)^3 ≤ 2*(R (Bᵀ *ᵥ o))^3 := by
        calc _ ≤ (5/4*R (Bᵀ *ᵥ o))^3 := by gcongr
          _ = 125/64*(R (Bᵀ *ᵥ o))^3 := by ring
          _ ≤ _ := by gcongr; norm_num
      unfold Q1; rw [qf_vv, abs_of_nonneg (sq_nonneg _)]
      have : (Bᵀ *ᵥ o ⬝ᵥ v)^2/(R (Bᵀ *ᵥ o))^3 ≤ 2*((Bᵀ *ᵥ o ⬝ᵥ v)^2/(hs GG o)^3) := by
        rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left r4 (sq_nonneg (Bᵀ *ᵥ o ⬝ᵥ v))]
      have := mul_le_mul_of_nonneg_left this (wt_nonneg hδ.le o)
      linarith
    have h3 := hcr v
    rw [vecMulVec_apply, abs_mul] at h1
    generalize (∫ o : V, wt δ o * ((Bᵀ *ᵥ o ⬝ᵥ v)^2/(hs GG o)^3)) = I at *
    have h4 : v ⬝ᵥ (N *ᵥ v) = κ0*I := by
      have : v ⬝ᵥ (N *ᵥ v) = 3/(8*Real.pi^2)*(1/2*I) := by rw [← h3]; field_simp
      rw [this]; simp only [κ0]; field_simp; ring
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_left (h1.trans h2) (show 0 ≤ κ0/2 by positivity)
    calc _ = κ0/2*(s^2*(Real.exp (-1)/100000)*(|v i| * |v i|)) := by simp only [c0]; ring
      _ ≤ _ := h5
      _ = _ := by ring
  -- the centre
  have hAd : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]; intro h0
    obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hz : B *ᵥ (B⁻¹ *ᵥ v) = v := by rw [mulVec_mulVec, mul_nonsing_inv B hBu, one_mulVec]
    apply hv
    rw [← hz]
    have : B⁻¹ *ᵥ v = 0 := by
      ext i
      have := hco (B⁻¹ *ᵥ v) i
      rw [hdN, hz, hv0, dotProduct_zero] at this
      by_contra hne
      have : 0 < |(B⁻¹ *ᵥ v) i| := abs_pos.mpr hne
      have : 0 < c0*s^2*|(B⁻¹ *ᵥ v) i|^2 := by positivity
      linarith
    rw [this, mulVec_zero]
  let x0 : V := A⁻¹ *ᵥ (-(1/2:ℝ) • b)
  have hAx : A *ᵥ x0 = -(1/2:ℝ) • b := by simp only [x0]; rw [mulVec_mulVec, mul_nonsing_inv A hAd, one_mulVec]
  let z := B⁻¹ *ᵥ x0
  have hz : B *ᵥ z = x0 := by simp only [z]; rw [mulVec_mulVec, mul_nonsing_inv B hBu, one_mulVec]
  have hxx : x0 ⬝ᵥ (A *ᵥ x0) = -(1/2)*((Bᵀ *ᵥ b) ⬝ᵥ z) := by
    rw [hdB, hz, hAx, dotProduct_smul, smul_eq_mul, dotProduct_comm]
  obtain ⟨i0, -, hi0⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |z i|) ⟨0, Finset.mem_univ _⟩
  let t := |z i0|
  have ht : ∀ i, |z i| ≤ t := fun i => hi0 i (Finset.mem_univ _)
  have ht0 : 0 ≤ t := abs_nonneg _
  have hup : x0 ⬝ᵥ (A *ᵥ x0) ≤ 3/2*(m*t) := by
    rw [hxx]
    have q : ∀ i, |(Bᵀ *ᵥ b) i * z i| ≤ m*t := fun i => by
      rw [abs_mul]; exact mul_le_mul (hb0 i) (ht i) (abs_nonneg _) hm.le
    have := (abs_le.mp (q 0)).1; have := (abs_le.mp (q 1)).1; have := (abs_le.mp (q 2)).1
    simp only [dotProduct, Fin.sum_univ_three]; linarith
  have hlow : c0*s^2*t^2 ≤ x0 ⬝ᵥ (A *ᵥ x0) := by
    have := hco z i0; rw [hdN, hz] at this; exact this
  have ht1 : t ≤ K2*u := by
    rcases ht0.eq_or_lt with h | h
    · rw [← h]; positivity
    · have h1 : c0*s^2*t ≤ 3/2*m := by
        have : (c0*s^2*t)*t ≤ (3/2*m)*t := by linarith
        exact le_of_mul_le_mul_right this h
      have : K2*u = 3/2*m/(c0*s^2) := by simp only [K2, u]; field_simp
      rw [this, le_div_iff₀ (by positivity)]; linarith
  have hx0' : 0 ≤ x0 ⬝ᵥ (A *ᵥ x0) := le_trans (by positivity) hlow
  have hx1 : x0 ⬝ᵥ (A *ᵥ x0) ≤ m := by
    have : t ≤ 1/2 := by linarith
    nlinarith
  -- the size
  let M := x0 ⬝ᵥ (A *ᵥ x0) - e
  let T := tau δ G
  have hTe : T = κ0*Phi δ G := by simp only [T, tau, hN.sq0, κ0]; field_simp; ring
  have hT1 : c1/a ≤ T := by
    rw [hTe]; have := mul_le_mul_of_nonneg_left (Phi_low hδ.le hN) hκ0.le
    refine le_trans (le_of_eq ?_) this; simp only [c1]; ring
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT1
  let q := 2*(m*a)/c1
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1/4 := by have : 8/c1*(m*a) = 4*q := by simp only [q]; ring
                           linarith
  have hqT : 2*m ≤ q*T := by
    calc 2*m = q*(c1/a) := by simp only [q]; field_simp
      _ ≤ _ := by gcongr
  have hτ' := abs_le.mp hτ
  have hM1 : (1-q)*T ≤ M := by simp only [M, T] at *; linarith [hτ'.1, hτ'.2]
  have hM2 : M ≤ (1+q)*T := by simp only [M, T] at *; linarith [hτ'.1, hτ'.2]
  have hM0 : 0 < M := lt_of_lt_of_le (mul_pos (by linarith) hT0) hM1
  let w := 3*ρ
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1/4 := by simp only [w]; linarith
  obtain ⟨p1, p2⟩ := Phi_two hδ.le hN hρ hY
  let F := κ0*Phi δ GG
  have hF1 : (1-w)*T ≤ F := by
    rw [hTe]; have := mul_le_mul_of_nonneg_left p1 hκ0.le; simp only [F, w]; linarith
  have hF2 : F ≤ (1+w)*T := by
    rw [hTe]; have := mul_le_mul_of_nonneg_left p2 hκ0.le; simp only [F, w]; linarith
  obtain ⟨hl, hlF, k1, k2⟩ := lam hT0 hq0 hq1 hw0 hw1 hM1 hM2 hF1 hF2
  generalize M/F = l at hl hlF k1 k2
  have hθτ : θ*tau δ (l • GG) = M := by
    rw [tau_smul hl, ← hlF]; simp only [θ, tau, F, κ0]; field_simp; ring
  let ε := 4*(q+w)
  have hε : ε ≤ K*(m*a + m/s^2) := by
    have : K*(m*a + m/s^2) = K*(m*a) + K*u := by simp only [u]; ring
    rw [this]
    have h1 : 4*q ≤ K*(m*a) := by
      calc 4*q = 8/c1*(m*a) := by simp only [q]; ring
        _ ≤ _ := by gcongr; simp only [K]; linarith
    have h2 : 4*w ≤ K*u := by
      calc 4*w = 12*K1*u := by simp only [w, ρ]; ring
        _ ≤ _ := by
          gcongr; simp only [K]
          have : 0 < 8/c1 := by positivity
          linarith
    simp only [ε]; linarith
  refine ⟨l • GG, x0, θ, hθ, hGY.smul hl, fun x => ?_, fun i j => ?_, fun o => ?_, ?_⟩
  · rw [mul_sub, hθτ, PP_smul hl]
    have e1 : θ*((x-x0) ⬝ᵥ (PP δ GG *ᵥ (x-x0))) = (x-x0) ⬝ᵥ (A *ᵥ (x-x0)) := by
      nth_rewrite 1 [hAP]; rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e1]
    rw [quad_centre hA hAx e x]; simp only [M]; ring
  · have h1 := PP_bound hδ hGY i j
    have h2 : θ ≤ 2 := by
      have d1 : GG.det = G.det*(1+Y).det := by
        rw [hGG, hN.eq]; unfold GY; rw [det_mul, det_mul, det_mul]; ring
      have d2 := det_low (Y := Y) fun i j => (hY.2 i j).trans hρ1
      have d3 : 1/2*Real.sqrt G.det ≤ Real.sqrt GG.det := by
        apply Real.le_sqrt_of_sq_le
        rw [mul_pow, Real.sq_sqrt hN.pd.det_pos.le, d1]
        have := hN.pd.det_pos; nlinarith
      rw [hN.sq0] at d3
      simp only [θ]; rw [div_le_iff₀ hdY]; linarith
    rw [hAP, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hθ]
    exact mul_le_mul h2 h1 (abs_nonneg _) (by norm_num)
  · have e1 : (hs (l • GG) o)^2 = l*((hs G o)^2 + qf Y (Bᵀ *ᵥ o)) := by
      rw [hs_smul hl, mul_pow, Real.sq_sqrt hl.le, hGG, GY_hs, hN.hh, Real.sq_sqrt]
      have := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).1
      nlinarith [sq_nonneg (R (Bᵀ *ᵥ o))]
    have e2 := abs_le.mp (qf_bound hY.2 (Bᵀ *ᵥ o))
    rw [← hN.hh] at e2
    rw [e1]
    have hh0 : 0 ≤ (hs G o)^2 := sq_nonneg _
    constructor
    · calc _ ≤ (l*(1-w))*(hs G o)^2 := by gcongr; linarith [k2, hε]
        _ = l*((1-w)*(hs G o)^2) := by ring
        _ ≤ _ := by gcongr; simp only [w]; linarith [e2.1]
    · calc _ ≤ l*((1+w)*(hs G o)^2) := by gcongr; simp only [w]; linarith [e2.2]
        _ = (l*(1+w))*(hs G o)^2 := by ring
        _ ≤ _ := by gcongr; linarith [k1, hε]
  · rw [← hz]
    calc _ ≤ a*R z := hN.hi' z
      _ ≤ a*(2*(K2*u)) := by gcongr; exact (R_max ht).trans (by gcongr)
      _ = 2*K2*(a*u) := by ring
      _ ≤ _ := by
        change _ ≤ K*(a*u); gcongr; simp only [K]
        have : 0 < 8/c1 := by positivity
        linarith

end OpenRange
