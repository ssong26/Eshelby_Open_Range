import Match

/-! The local minimum and its Euler equation. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

instance : FirstCountableTopology Mat := inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

def ip (M Y : Mat) : ℝ := ∑ i, ∑ j, M i j * Y i j
def GY (B Y : Mat) : Mat := B * (1 + Y) * Bᵀ
def KK (ρ : ℝ) : Set Mat := {Y | Yᵀ = Y ∧ ∀ i j, |Y i j| ≤ ρ}

theorem ip_tr (M Y : Mat) : ip M Y = (Mᵀ * Y).trace := by
  unfold ip; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem ip_conj (B P Y : Mat) : ip (Bᵀ * P * B) Y = ip P (B * Y * Bᵀ) := by
  have e : (Bᵀ * P * B)ᵀ * Y = Bᵀ * (Pᵀ * B * Y) := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [ip_tr, ip_tr, e, Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
theorem ip_add (M Y X : Mat) : ip M (Y + X) = ip M Y + ip M X := by
  unfold ip; simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
theorem ip_add' (M N Y : Mat) : ip (M + N) Y = ip M Y + ip N Y := by
  unfold ip; simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
theorem ip_smul (t : ℝ) (M X : Mat) : ip M (t • X) = t * ip M X := by
  unfold ip; simp only [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
theorem ip_cont (M : Mat) : Continuous (ip M) := by unfold ip; fun_prop
theorem ip_bound {M Y : Mat} {m ρ : ℝ} (h1 : ∀ i j, |M i j| ≤ m) (h2 : ∀ i j, |Y i j| ≤ ρ) : |ip M Y| ≤ 9*(m*ρ) := by
  have hm : 0 ≤ m := (abs_nonneg _).trans (h1 0 0)
  unfold ip
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => (show |M i j * Y i j| ≤ m*ρ from by
      rw [abs_mul]; exact mul_le_mul (h1 i j) (h2 i j) (abs_nonneg _) hm))).trans (le_of_eq ?_))
  simp only [Fin.sum_univ_three]; ring
theorem ip_vv (M : Mat) (v : V) : ip M (vecMulVec v v) = v ⬝ᵥ (M *ᵥ v) := by
  simp only [ip, vecMulVec_apply, dotProduct, mulVec, Fin.sum_univ_three]; ring
theorem qf_vv (v η : V) : qf (vecMulVec v v) η = (η ⬝ᵥ v)^2 := by
  simp only [qf, vecMulVec_apply, dotProduct, mulVec, Fin.sum_univ_three]; ring

theorem GY_form (B Y : Mat) (o : V) : o ⬝ᵥ (GY B Y *ᵥ o) = (R (Bᵀ *ᵥ o))^2 + qf Y (Bᵀ *ᵥ o) := by
  unfold GY qf
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, add_mulVec, one_mulVec, dotProduct_add, dot_self_R]
theorem GY_hs (B Y : Mat) (o : V) : hs (GY B Y) o = Real.sqrt ((R (Bᵀ *ᵥ o))^2 + qf Y (Bᵀ *ᵥ o)) := by
  unfold hs; rw [GY_form]

theorem KK_half {ρ : ℝ} (hρ : ρ ≤ 1/6) {Y : Mat} (hY : Y ∈ KK ρ) (η : V) : |qf Y η| ≤ 1/2*(R η)^2 := by
  refine (qf_bound hY.2 η).trans ?_
  gcongr; linarith

theorem GY_pd {G B : Mat} {s a : ℝ} (hN : Nrm G B s a) {ρ : ℝ} (hρ : ρ ≤ 1/6) {Y : Mat} (hY : Y ∈ KK ρ) :
    (GY B Y).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
  · unfold Matrix.IsHermitian GY
    rw [conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_mul, transpose_transpose, transpose_add, transpose_one, hY.1, Matrix.mul_assoc]
  · rw [star_trivial, GY_form]
    have h1 := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ x))).1
    have h2 : 0 < R (Bᵀ *ᵥ x) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos hx)) (hN.lo x)
    have : 0 < (R (Bᵀ *ᵥ x))^2 := by positivity
    linarith

theorem KK_cpt (ρ : ℝ) : IsCompact (KK ρ) := by
  have h1 : IsCompact {Y : Mat | ∀ i j, Y i j ∈ Icc (-ρ) ρ} := by
    have : {Y : Mat | ∀ i j, Y i j ∈ Icc (-ρ) ρ} = Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 => Icc (-ρ) ρ := by
      ext Y; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun Y hY i j => abs_le.mp (hY.2 i j)
  have h2 : KK ρ = {Y : Mat | Yᵀ = Y} ∩ ⋂ i, ⋂ j, {Y : Mat | |Y i j| ≤ ρ} := by
    ext Y; simp [KK]
  rw [h2]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun i => isClosed_iInter fun j => ?_)
  exact isClosed_le (by fun_prop) continuous_const

theorem sum2 {f : Fin 3 → Fin 3 → V → ℝ} (i0 : ∀ i j, Integrable (f i j)) :
    Integrable (fun o => ∑ i, ∑ j, f i j o) ∧ ∫ o, ∑ i, ∑ j, f i j o = ∑ i, ∑ j, ∫ o, f i j o := by
  have i1 : ∀ i, Integrable fun o : V => ∑ j, f i j o := fun i => integrable_finsetSum _ (fun j _ => i0 i j)
  refine ⟨integrable_finsetSum _ (fun i _ => i1 i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => i1 i)]
  exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => i0 i j)

/-- pairing with `P` -/
theorem pairP {δ : ℝ} (hδ : 0 ≤ δ) {G' : Mat} (hG : G'.PosDef) (Z : Mat) :
    Integrable (fun o : V => wt δ o * (qf Z o/(hs G' o)^3)) ∧
    ip (PP δ G') Z = Real.sqrt G'.det/(4*Real.pi) * ∫ o : V, wt δ o * (qf Z o/(hs G' o)^3) := by
  have e : ∀ o : V, wt δ o * (qf Z o/(hs G' o)^3) = ∑ i, ∑ j, Z i j * (wt δ o * (o i * o j/(hs G' o)^3)) := by
    intro o; simp only [qf, mulVec, dotProduct, Fin.sum_univ_three]; ring
  have i0 := fun i j => (coord_int hδ hG i j).const_mul (Z i j)
  obtain ⟨h1, h2⟩ := sum2 i0
  have e0 : (fun o : V => wt δ o * (qf Z o/(hs G' o)^3)) = fun o => ∑ i, ∑ j, Z i j * (wt δ o * (o i * o j/(hs G' o)^3)) := funext e
  rw [e0]
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [integral_const_mul]
  simp only [ip, PP, of_apply, Fin.sum_univ_three]
  ring

theorem int3 {f g h : V → ℝ} (i1 : Integrable f) (i2 : Integrable g) (i3 : Integrable h) (a b : ℝ) :
    Integrable (fun o => f o - a*g o + b*h o) ∧ ∫ o, (f o - a*g o + b*h o) = (∫ o, f o) - a*(∫ o, g o) + b*∫ o, h o := by
  have j := i1.sub (i2.const_mul a)
  refine ⟨j.add (i3.const_mul b), ?_⟩
  have h1 := integral_add j (i3.const_mul b)
  have h2 := integral_sub i1 (i2.const_mul a)
  rw [integral_const_mul] at h1 h2
  rw [← h2]; exact h1

theorem qf_conj (B Y : Mat) (o : V) : qf (B * Y * Bᵀ) o = qf Y (Bᵀ *ᵥ o) := by
  unfold qf; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem small_L {L C τ : ℝ} (hτ : 0 < τ) (h : ∀ t, |t| < τ → 0 ≤ t*L + t^2*C) : L = 0 := by
  by_contra hL
  have hLp : 0 < |L| := abs_pos.mpr hL
  let v := min (1/(2*(|C|+1))) (τ/(2*|L|))
  have hv : 0 < v := lt_min (by positivity) (by positivity)
  have h1 : v*|L| < τ := by
    calc v*|L| ≤ τ/(2*|L|)*|L| := by gcongr; exact min_le_right _ _
      _ = τ/2 := by field_simp
      _ < τ := by linarith
  have h2 := h (-(L*v)) (by rw [abs_neg, abs_mul, abs_of_pos hv, mul_comm]; exact h1)
  have h3 : v*C ≤ 1/2 := by
    have : v*(|C|+1) ≤ 1/2 := by
      calc v*(|C|+1) ≤ 1/(2*(|C|+1))*(|C|+1) := by gcongr; exact min_le_left _ _
        _ = 1/2 := by field_simp
    nlinarith [le_abs_self C]
  have h4 : 0 < L^2*v := by positivity
  have h5 : -(L*v)*L + (-(L*v))^2*C = L^2*v*(v*C - 1) := by ring
  rw [h5] at h2
  nlinarith

section
variable {δ : ℝ} (hδ : 0 ≤ δ) {G B : Mat} {s a : ℝ} (hN : Nrm G B s a)
include hδ hN

theorem Phi_cont {ρ : ℝ} (hρ : ρ ≤ 1/6) : ContinuousOn (fun Y => Phi δ (GY B Y)) (KK ρ) := by
  have hb : Integrable fun o : V => wt δ o * (2*(1/R (Bᵀ *ᵥ o))) :=
    f_int hδ hN (f := fun η => 2*(1/R η)) ((R_meas.const_div 1).const_mul 2) (C := 2) fun η => by
      rw [abs_of_nonneg (mul_nonneg zero_le_two (one_div_nonneg.mpr (R_nonneg _)))]
  unfold Phi
  refine continuousOn_of_dominated (bound := fun o : V => wt δ o * (2*(1/R (Bᵀ *ᵥ o)))) (fun Y hY => ?_) (fun Y hY => ?_) hb ?_
  · exact (Phi_int hδ (GY_pd hN hρ hY)).aestronglyMeasurable
  · filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have h2 : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
    have h1 := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).1
    rw [GY_hs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ o), abs_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hδ o)
    have h3 : R (Bᵀ *ᵥ o)/2 ≤ Real.sqrt ((R (Bᵀ *ᵥ o))^2 + qf Y (Bᵀ *ᵥ o)) := by
      apply Real.le_sqrt_of_sq_le; nlinarith
    calc _ ≤ 1/(R (Bᵀ *ᵥ o)/2) := one_div_le_one_div_of_le (by positivity) h3
      _ = _ := by field_simp
  · filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have h2 : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
    simp only [GY_hs]
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun Y hY => ?_)
    · exact (Real.continuous_sqrt.comp (continuous_const.add (qf_contY _))).continuousOn
    · have h1 := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).1
      exact (Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_pos h2])).ne'

/-- lower bound of `Φ` near `G` -/
theorem Phi_lower {ρ : ℝ} (hρ : ρ ≤ 1/6) {Y : Mat} (hY : Y ∈ KK ρ) (i j : Fin 3) :
    Phi δ G - 1/2 * (∫ o : V, wt δ o * (qf Y (Bᵀ *ᵥ o)/(hs G o)^3)) + 1/8*(s^2*(Real.exp (-1)/50000000)*|Y i j|^2) ≤ Phi δ (GY B Y) := by
  have i1 := Phi_int hδ hN.pd
  have i2 := (pairP hδ hN.pd (B * Y * Bᵀ)).1
  simp only [qf_conj] at i2
  have i3 := Q2_int hδ hN Y
  have i4 := Phi_int hδ (GY_pd hN hρ hY)
  have h1 := Q2_low hδ hN hY.1 i j
  have h2 : ∫ o : V, (wt δ o * (1/hs G o) - 1/2*(wt δ o * (qf Y (Bᵀ *ᵥ o)/(hs G o)^3)) + 1/8*(wt δ o * Q2 Y (Bᵀ *ᵥ o))) ≤
      Phi δ (GY B Y) := by
    refine integral_mono_ae (int3 i1 i2 i3 (1/2) (1/8)).1 i4 ?_
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have h2 : 0 < R (Bᵀ *ᵥ o) := lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
    have := exp_lo h2 (KK_half hρ hY (Bᵀ *ᵥ o))
    rw [GY_hs, hN.hh]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (wt_nonneg hδ o))
    unfold Q2; field_simp
  rw [(int3 i1 i2 i3 (1/2) (1/8)).2] at h2
  change Phi δ G - _ + _ ≤ _ at h2
  linarith

/-- upper bound of `Φ` near an arbitrary point -/
theorem Phi_upper {ρ : ℝ} (hρ : ρ ≤ 1/6) {Y : Mat} (hY : Y ∈ KK ρ) (X : Mat) : ∃ C τ, 0 < τ ∧ ∀ t, |t| < τ →
    Y + t • X ∈ KK ρ → Phi δ (GY B (Y + t • X)) ≤
      Phi δ (GY B Y) - t*(1/2 * (∫ o : V, wt δ o * (qf X (Bᵀ *ᵥ o)/(hs (GY B Y) o)^3))) + t^2*C := by
  obtain ⟨m, hm⟩ := ent X
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  have hpd := GY_pd hN hρ hY
  have i1 := Phi_int hδ hpd
  have i2 := (pairP hδ hpd (B * X * Bᵀ)).1
  simp only [qf_conj] at i2
  have hr : ∀ o : V, o ≠ 0 → 0 < R (Bᵀ *ᵥ o) := fun o ho =>
    lt_of_lt_of_le (mul_pos hN.spos (Pole.rpos ho)) (hN.lo o)
  have hr0 : ∀ o : V, 1/2*(R (Bᵀ *ᵥ o))^2 ≤ (hs (GY B Y) o)^2 := by
    intro o
    have h1 := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).1
    rw [GY_hs, Real.sq_sqrt (by nlinarith [sq_nonneg (R (Bᵀ *ᵥ o))])]; linarith
  have hq : ∀ o : V, |qf X (Bᵀ *ᵥ o)| ≤ 6*m*(hs (GY B Y) o)^2 := fun o => by
    refine (qf_bound hm _).trans ?_
    have := mul_le_mul_of_nonneg_left (hr0 o) (show 0 ≤ 6*m by positivity)
    linarith
  have i3 : Integrable fun o : V => wt δ o * ((qf X (Bᵀ *ᵥ o))^2/(hs (GY B Y) o)^5) := by
    refine hs_int hδ hpd (C := 36*m^2) ?_ fun o => ?_
    · exact (((qf_cont X).comp (by unfold mulVec dotProduct; fun_prop)).measurable.pow_const 2).div ((hs_meas _).pow_const 5)
    · have h0 : 0 ≤ hs (GY B Y) o := Real.sqrt_nonneg _
      rw [abs_of_nonneg (by positivity)]
      rcases h0.eq_or_lt with h | h
      · rw [← h]; simp
      · rw [div_le_iff₀ (by positivity)]
        have := pow_le_pow_left₀ (abs_nonneg _) (hq o) 2
        rw [sq_abs] at this
        exact this.trans (le_of_eq (by field_simp; ring))
  refine ⟨∫ o : V, wt δ o * ((qf X (Bᵀ *ᵥ o))^2/(hs (GY B Y) o)^5), 1/(12*(m+1)), by positivity, fun t ht hYt => ?_⟩
  have i4 := Phi_int hδ (GY_pd hN hρ hYt)
  have h2 : Phi δ (GY B (Y + t • X)) ≤ ∫ o : V, (wt δ o * (1/hs (GY B Y) o) - t*(1/2)*(wt δ o * (qf X (Bᵀ *ᵥ o)/(hs (GY B Y) o)^3)) +
      t^2*(wt δ o * ((qf X (Bᵀ *ᵥ o))^2/(hs (GY B Y) o)^5))) := by
    refine integral_mono_ae i4 (int3 i1 i2 i3 (t*(1/2)) (t^2)).1 ?_
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have h2 : 0 < hs (GY B Y) o := hs_pos hpd ho
    have h3 : |t * qf X (Bᵀ *ᵥ o)| ≤ 1/2*(hs (GY B Y) o)^2 := by
      rw [abs_mul]
      calc |t| * |qf X (Bᵀ *ᵥ o)| ≤ 1/(12*(m+1))*(6*m*(hs (GY B Y) o)^2) := by
            have := hq o; gcongr
        _ = (m/(m+1))*(1/2*(hs (GY B Y) o)^2) := by field_simp; ring
        _ ≤ 1*(1/2*(hs (GY B Y) o)^2) := by
            gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    have := exp_up h2 h3
    have e : hs (GY B (Y + t • X)) o = Real.sqrt ((hs (GY B Y) o)^2 + t * qf X (Bᵀ *ᵥ o)) := by
      rw [GY_hs, qf_add, qf_smul]
      have h1 := (abs_le.mp (KK_half hρ hY (Bᵀ *ᵥ o))).1
      rw [GY_hs, Real.sq_sqrt (by nlinarith [sq_nonneg (R (Bᵀ *ᵥ o))]), add_assoc]
    rw [e]
    refine (mul_le_mul_of_nonneg_left this (wt_nonneg hδ o)).trans (le_of_eq ?_)
    field_simp
  rw [(int3 i1 i2 i3 (t*(1/2)) (t^2)).2, mul_assoc t] at h2
  exact h2

/-- the critical point -/
theorem crit {N : Mat} {m ρ : ℝ} (hρ0 : 0 < ρ) (hρ : ρ ≤ 1/6)
    (hM : ∀ i j, |(N - Bᵀ * PP δ G * B) i j| ≤ m)
    (hlarge : 72*(8*Real.pi^2/3)*m < s^2*(Real.exp (-1)/50000000)*ρ) :
    ∃ Y ∈ KK ρ, ∀ v : V, (8*Real.pi^2/3)*(v ⬝ᵥ (N *ᵥ v)) =
      1/2*∫ o : V, wt δ o * ((Bᵀ *ᵥ o ⬝ᵥ v)^2/(hs (GY B Y) o)^3) := by
  have hp := Real.pi_pos
  let κ := 8*Real.pi^2/3
  have hκ : 0 < κ := by positivity
  let J := fun Y => Phi δ (GY B Y) + κ*ip N Y
  have hJ : ContinuousOn J (KK ρ) := (Phi_cont hδ hN hρ).add (continuous_const.mul (ip_cont N)).continuousOn
  have h0 : (0 : Mat) ∈ KK ρ := ⟨transpose_zero, fun i j => by simp [hρ0.le]⟩
  obtain ⟨Y, hY, hmin⟩ := (KK_cpt ρ).exists_isMinOn ⟨0, h0⟩ hJ
  have hG0 : GY B 0 = G := by unfold GY; rw [add_zero, mul_one, hN.eq]
  have hkey : ∀ Z ∈ KK ρ, κ*ip (Bᵀ * PP δ G * B) Z = 1/2*∫ o : V, wt δ o * (qf Z (Bᵀ *ᵥ o)/(hs G o)^3) := by
    intro Z _
    rw [ip_conj, (pairP hδ hN.pd _).2, hN.sq0]; simp only [qf_conj, κ]; field_simp; ring
  -- the minimum is not on the boundary
  have hint : ∀ i j, |Y i j| < ρ := by
    intro i j
    refine lt_of_le_of_ne (hY.2 i j) fun heq => ?_
    have h1 := hmin h0
    have h2 := Phi_lower hδ hN hρ hY i j
    have h3 := hkey Y hY
    have h4 : ip N Y = ip (Bᵀ * PP δ G * B) Y + ip (N - Bᵀ * PP δ G * B) Y := by
      rw [← ip_add', add_sub_cancel]
    have h5 := (abs_le.mp (ip_bound hM hY.2)).1
    have h6 : J Y ≤ J 0 := h1
    simp only [J] at h6
    have h7 : ip N 0 = 0 := by simp [ip]
    rw [hG0, h7, h4, mul_add, h3] at h6
    rw [heq] at h2
    have h8 := mul_le_mul_of_nonneg_left h5 hκ.le
    have h9 : 72*κ*m*ρ < s^2*(Real.exp (-1)/50000000)*ρ*ρ := mul_lt_mul_of_pos_right hlarge hρ0
    nlinarith
  refine ⟨Y, hY, fun v => ?_⟩
  let X := vecMulVec v v
  have hX : Xᵀ = X := by ext i j; simp [X, vecMulVec_apply, mul_comm]
  obtain ⟨C, τ, hτ, hup⟩ := Phi_upper hδ hN hρ hY X
  -- small perturbations stay admissible
  obtain ⟨m', hm'⟩ := ent X
  have hm0 : 0 ≤ m' := (abs_nonneg _).trans (hm' 0 0)
  obtain ⟨g, hg, hgY⟩ : ∃ g > 0, ∀ i j, |Y i j| + g ≤ ρ := by
    obtain ⟨q, -, hq⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3 × Fin 3)) (fun q => |Y q.1 q.2|) ⟨(0,0), Finset.mem_univ _⟩
    refine ⟨ρ - |Y q.1 q.2|, by linarith [hint q.1 q.2], fun i j => ?_⟩
    have := hq (i, j) (Finset.mem_univ _); simp only at this; linarith
  have hadm : ∀ t, |t| < g/(m'+1) → Y + t • X ∈ KK ρ := by
    intro t ht
    refine ⟨by rw [transpose_add, transpose_smul, hY.1, hX], fun i j => ?_⟩
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans (le_trans ?_ (hgY i j))
    gcongr
    rw [abs_mul]
    calc |t| * |X i j| ≤ g/(m'+1)*m' := mul_le_mul ht.le (hm' i j) (abs_nonneg _) (by positivity)
      _ = g*(m'/(m'+1)) := by ring
      _ ≤ g*1 := by gcongr; rw [div_le_one (by positivity)]; linarith
      _ = g := mul_one g
  have hL := small_L (L := κ*ip N X - 1/2*∫ o : V, wt δ o * (qf X (Bᵀ *ᵥ o)/(hs (GY B Y) o)^3)) (C := C)
    (τ := min τ (g/(m'+1))) (lt_min hτ (by positivity)) (fun t ht => by
      have a1 := hadm t (ht.trans_le (min_le_right _ _))
      have a2 := hup t (ht.trans_le (min_le_left _ _)) a1
      have a3 : J Y ≤ J (Y + t • X) := hmin a1
      simp only [J] at a3
      rw [ip_add, ip_smul] at a3
      linarith)
  simp only [X, ip_vv, qf_vv] at hL
  change κ * _ = _; linarith
end

end OpenRange
