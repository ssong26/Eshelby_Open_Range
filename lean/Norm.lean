import Close
import Shape

/-! Normalisation: every ellipsoid is moved to volume 1 and centre 0. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-- `S` in the coordinates `y`, where `x = x0 + r y` -/
def res (x0 : V) (r : ℝ) (S : Set V) : Set V := {y | x0 + r • y ∈ S}

theorem res_vol (x0 : V) {r : ℝ} (hr : 0 < r) (S : Set V) : volume (res x0 r S) = ENNReal.ofReal ((r^3)⁻¹) * volume S := by
  have h := Measure.addHaar_preimage_smul (volume : Measure V) hr.ne' ((fun y => x0 + y) ⁻¹' S)
  rw [measure_preimage_add, abs_of_pos (by positivity), Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  exact h

def resH (x0 : V) {r : ℝ} (hr : r ≠ 0) : V ≃ₜ V := (Homeomorph.smulOfNeZero r hr).trans (Homeomorph.addLeft x0)

theorem res_eq (x0 : V) {r : ℝ} (hr : r ≠ 0) (S : Set V) : res x0 r S = resH x0 hr ⁻¹' S := rfl

theorem res_open (x0 : V) {r : ℝ} (hr : 0 < r) {S : Set V} (h : IsOpen S) : IsOpen (res x0 r S) := by
  rw [res_eq x0 hr.ne']; exact h.preimage (resH x0 hr.ne').continuous

theorem res_back (x0 : V) {r : ℝ} (hr : 0 < r) (x : V) : x0 + r • (r⁻¹ • (x - x0)) = x := by
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]

theorem res_ne (x0 : V) {r : ℝ} (hr : 0 < r) {S : Set V} (h : S.Nonempty) : (res x0 r S).Nonempty := by
  obtain ⟨x, hx⟩ := h
  exact ⟨r⁻¹ • (x - x0), by change x0 + r • _ ∈ S; rw [res_back x0 hr]; exact hx⟩

theorem res_bdd (x0 : V) {r : ℝ} (hr : 0 < r) {S : Set V} (h : Bornology.IsBounded S) : Bornology.IsBounded (res x0 r S) := by
  have h1 := (resH x0 hr.ne').isCompact_preimage.mpr h.isCompact_closure
  refine h1.isBounded.subset fun y hy => subset_closure (s := S) hy

theorem res_lip (x0 : V) {r : ℝ} (hr : 0 < r) {S : Set V} (h : LipDom S) : LipDom (res x0 r S) := by
  intro p hp
  have hp' : x0 + r • p ∈ frontier S := by
    rw [res_eq x0 hr.ne', ← (resH x0 hr.ne').preimage_frontier] at hp; exact hp
  obtain ⟨e, g, K, hg, he⟩ := h _ hp'
  refine ⟨e, fun u => r⁻¹ * (g ((e x0).1 + r • u) - (e x0).2), ‖r⁻¹‖₊*(K*‖r‖₊), ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v => ?_
    have h1 := hg.dist_le_mul ((e x0).1 + r • u) ((e x0).1 + r • v)
    rw [dist_add_left, dist_smul₀] at h1
    rw [Real.dist_eq, ← mul_sub, abs_mul, sub_sub_sub_cancel_right, ← Real.dist_eq]
    calc _ ≤ |r⁻¹| * (K*(‖r‖*dist u v)) := by gcongr
      _ = _ := by push_cast; rw [Real.norm_eq_abs, Real.norm_eq_abs]; ring
  · have hc : Tendsto (fun y : V => x0 + r • y) (𝓝 p) (𝓝 (x0 + r • p)) :=
      (continuous_const.add (continuous_const_smul r)).tendsto p
    filter_upwards [hc.eventually he] with y hy
    change x0 + r • y ∈ S ↔ _
    rw [hy, map_add, map_smul]
    simp only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rw [inv_mul_lt_iff₀ hr]
    constructor <;> intro h <;> linarith

theorem res_conv (x0 : V) {r : ℝ} (hr : 0 < r) (S : Set V) {k : V → ℝ} {h : ℝ} (hh : h ≠ 0)
    (hk : ∀ z, k (r • z) = h * k z) (y : V) : conv (chi (res x0 r S)) k y = (h*r^3)⁻¹ * conv (chi S) k (x0 + r • y) := by
  unfold Pole.conv
  have h1 := Measure.integral_comp_smul (volume : Measure V) (fun u => k (r • y - u) * chi S (x0 + u)) r
  have h2 := integral_add_left_eq_self (μ := (volume : Measure V)) (fun u => k (x0 + r • y - u) * chi S u) x0
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, abs_of_pos (by positivity), smul_eq_mul] at h1
  have e1 : ∀ u : V, k (x0 + r • y - (x0 + u)) = k (r • y - u) := fun u => by congr 1; abel
  simp only [e1] at h2
  rw [← h2]
  have e2 : ∀ u : V, k (r • y - r • u) * chi S (x0 + r • u) = h*(k (y - u) * chi (res x0 r S) u) := fun u => by
    rw [← smul_sub, hk, mul_assoc]; rfl
  simp only [e2] at h1
  rw [integral_const_mul] at h1
  have : ∫ u, k (y - u) * chi (res x0 r S) u = h⁻¹*(h*∫ u, k (y - u) * chi (res x0 r S) u) := by field_simp
  rw [this, h1]; field_simp

theorem quad_res (A : Mat) (b : V) (e : ℝ) (x0 : V) (r : ℝ) (hr : 0 < r) (y : V) :
    quad A (r⁻¹ • (b + A *ᵥ x0 + x0 ᵥ* A)) ((r^2)⁻¹ * quad A b e x0) y = (r^2)⁻¹ * quad A b e (x0 + r • y) := by
  unfold quad
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have h1 : (A *ᵥ x0) ⬝ᵥ y = y ⬝ᵥ (A *ᵥ x0) := dotProduct_comm _ _
  have h2 : (x0 ᵥ* A) ⬝ᵥ y = x0 ⬝ᵥ (A *ᵥ y) := (dotProduct_mulVec _ _ _).symm
  rw [h1, h2]; field_simp; ring

/-- axes of an ellipsoid of volume 1 -/
theorem nrm {G : Mat} (hG : G.PosDef) (h0 : Real.sqrt G.det = 3/(4*Real.pi)) :
    ∃ (B : Mat) (s a : ℝ) (v : V), Nrm G B s a ∧ R v = a ∧ v ⬝ᵥ (G⁻¹ *ᵥ v) = 1 := by
  have hp := Real.pi_pos
  have hpi := Real.pi_lt_d2
  have hpi' := Real.pi_gt_three
  have hGu : IsUnit G.det := isUnit_iff_ne_zero.mpr hG.det_pos.ne'
  obtain ⟨X⟩ := axes hG (H := G⁻¹) (nonsing_inv_mul G hGu)
  let q : Fin 3 → ℝ := fun j => Real.sqrt (X.l j)
  have hq : ∀ j, 0 < q j := fun j => Real.sqrt_pos.mpr (X.pos j)
  have hq2 : ∀ j, q j * q j = X.l j := fun j => Real.mul_self_sqrt (X.pos j).le
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) q ⟨0, Finset.mem_univ _⟩
  obtain ⟨i2, -, hi2⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 3)) q ⟨0, Finset.mem_univ _⟩
  have ha : ∀ j, q j ≤ q i1 := fun j => hi1 j (Finset.mem_univ _)
  have hs : ∀ j, q i2 ≤ q j := fun j => hi2 j (Finset.mem_univ _)
  let B : Mat := X.U * diagonal q
  have hBt : Bᵀ = diagonal q * X.Uᵀ := by simp only [B, transpose_mul, diagonal_transpose]
  have hGB : G = B * Bᵀ := by
    rw [hBt]; simp only [B]
    calc G = X.U * diagonal X.l * X.Uᵀ := X.eqG
      _ = X.U * (diagonal q * diagonal q) * X.Uᵀ := by rw [diagonal_mul_diagonal]; simp only [hq2]
      _ = _ := by simp only [Matrix.mul_assoc]
  have hdet : |B.det| = 3/(4*Real.pi) := by
    rw [← h0, hGB, det_mul B, det_transpose, Real.sqrt_mul_self_eq_abs]
  have hprod : q 0 * q 1 * q 2 = 3/(4*Real.pi) := by
    have hU : |X.U.det| = 1 := by
      have := congrArg det X.left
      rw [det_mul, det_transpose, det_one] at this
      have h2 : |X.U.det| * |X.U.det| = 1 := by rw [← abs_mul, this, abs_one]
      nlinarith [abs_nonneg X.U.det]
    rw [← hdet]; simp only [B]
    rw [det_mul, det_diagonal, Fin.prod_univ_three, abs_mul, hU, one_mul, abs_of_pos (mul_pos (mul_pos (hq 0) (hq 1)) (hq 2))]
  have hBne : B.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet; have : 0 < 3/(4*Real.pi) := by positivity
    linarith
  have hBu : IsUnit B.det := isUnit_iff_ne_zero.mpr hBne
  have hUR : ∀ v : V, R (X.Uᵀ *ᵥ v) = R v := fun v => by
    have : (R (X.Uᵀ *ᵥ v))^2 = (R v)^2 := by
      rw [← dot_self_R, ← dot_self_R, dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, X.right, one_mulVec]
    exact (sq_eq_sq₀ (R_nonneg _) (R_nonneg _)).mp this
  have hUR' : ∀ v : V, R (X.U *ᵥ v) = R v := fun v => by
    rw [← hUR (X.U *ᵥ v), mulVec_mulVec, X.left, one_mulVec]
  have dlo : ∀ v : V, q i2 * R v ≤ R (diagonal q *ᵥ v) := fun v => by
    apply le_of_sq_le_sq _ (R_nonneg _)
    rw [mul_pow, R_sq, R_sq]; simp only [mulVec_diagonal]
    have : ∀ j, (q i2)^2*(v j)^2 ≤ (q j * v j)^2 := fun j => by
      rw [mul_pow]; have := hs j; have := hq i2; gcongr
    linarith [this 0, this 1, this 2]
  have dhi : ∀ v : V, R (diagonal q *ᵥ v) ≤ q i1 * R v := fun v => by
    apply le_of_sq_le_sq _ (mul_nonneg (hq _).le (R_nonneg _))
    rw [mul_pow, R_sq, R_sq]; simp only [mulVec_diagonal]
    have : ∀ j, (q j * v j)^2 ≤ (q i1)^2*(v j)^2 := fun j => by
      rw [mul_pow]; have := ha j; have := hq j; gcongr
    linarith [this 0, this 1, this 2]
  have q0 := hq 0; have q1 := hq 1; have q2 := hq 2
  have p1 : q 0 * q 1 * q 2 ≤ (q i1)^3 := by
    have a0 := ha 0; have a1 := ha 1; have a2 := ha 2
    calc _ ≤ q i1 * q i1 * q i1 := by gcongr
      _ = _ := by ring
  have p2 : (q i2)^3 ≤ q 0 * q 1 * q 2 := by
    have a0 := hs 0; have a1 := hs 1; have a2 := hs 2; have := hq i2
    calc _ = q i2 * q i2 * q i2 := by ring
      _ ≤ _ := by gcongr
  have p3 : q 0 * q 1 * q 2 ≤ q i2 * (q i1)^2 := by
    have a0 := ha 0; have a1 := ha 1; have a2 := ha 2
    have h : i2 = 0 ∨ i2 = 1 ∨ i2 = 2 := by fin_cases i2 <;> simp
    rcases h with h | h | h <;> rw [h]
    · calc _ = q 0 * (q 1 * q 2) := by ring
        _ ≤ q 0 * (q i1 * q i1) := by gcongr
        _ = _ := by ring
    · calc _ = q 1 * (q 0 * q 2) := by ring
        _ ≤ q 1 * (q i1 * q i1) := by gcongr
        _ = _ := by ring
    · calc _ = q 2 * (q 0 * q 1) := by ring
        _ ≤ q 2 * (q i1 * q i1) := by gcongr
        _ = _ := by ring
  have c1 : (1/2)^3 ≤ 3/(4*Real.pi) := by rw [le_div_iff₀ (by positivity)]; linarith
  have c2 : 3/(4*Real.pi) ≤ 1^3 := by rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨B, q i2, q i1, X.U *ᵥ (q i1 • Pi.single i1 1), ⟨hG, hGB, hdet, h0, hq _, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (by norm_num) (p2.trans (hprod.le.trans c2))
  · exact le_of_pow_le_pow_left₀ (n := 3) (by norm_num) (hq _).le (c1.trans (hprod.ge.trans p1))
  · rw [← hprod]; exact p3
  · intro v; rw [hBt, ← mulVec_mulVec, ← hUR v]; exact dlo _
  · intro v; rw [hBt, ← mulVec_mulVec, ← hUR v]; exact dhi _
  · intro v; simp only [B]; rw [← mulVec_mulVec, hUR']; exact dlo _
  · intro o; unfold OpenRange.hs
    rw [hGB, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, dot_self_R, Real.sqrt_sq (R_nonneg _)]
  · intro x
    rw [hGB, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← transpose_nonsing_inv, vecMul_transpose, dot_self_R]
  · rw [hUR']
    have h3 : (R (q i1 • (Pi.single i1 1 : V)))^2 = (q i1)^2 := by
      rw [R_sq]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      fin_cases i1 <;> simp
    exact (sq_eq_sq₀ (R_nonneg _) (hq _).le).mp h3
  · have key : ∀ w : V, (X.U *ᵥ w) ⬝ᵥ (G⁻¹ *ᵥ (X.U *ᵥ w)) = w ⬝ᵥ (diagonal (fun j => (X.l j)⁻¹) *ᵥ w) := fun w => by
      calc _ = (X.U *ᵥ w) ⬝ᵥ ((X.U * diagonal (fun j => (X.l j)⁻¹) * X.Uᵀ) *ᵥ (X.U *ᵥ w)) := by rw [← X.eqH]
        _ = _ := by
          have h : X.Uᵀ *ᵥ (X.U *ᵥ w) = w := by rw [mulVec_mulVec, X.left, one_mulVec]
          rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, h]
    rw [key, diag_dot]
    have := hq2 i1; have h4 := hq i1; have h5 := X.pos i1
    have : ∀ j, (X.l j)⁻¹ * ((q i1 • (Pi.single i1 1 : V)) j)^2 = if j = i1 then 1 else 0 := by
      intro j
      by_cases hj : j = i1
      · subst hj; simp; rw [pow_two, this]; field_simp
      · simp [hj]
    simp only [this]; simp

end OpenRange
