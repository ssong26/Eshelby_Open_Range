import Plane
import Theta

/-! Potentials of ellipsoids: quadratic inside, never below that quadratic outside. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

def hs (G : Mat) (o : V) : ℝ := Real.sqrt (o ⬝ᵥ (G *ᵥ o))
/-- open ellipsoid with centre `0` -/
def EG (G : Mat) : Set V := {x | x ⬝ᵥ (G⁻¹ *ᵥ x) < 1}
def Phi (δ : ℝ) (G : Mat) : ℝ := ∫ o : V, wt δ o * (1/hs G o)
def tau (δ : ℝ) (G : Mat) : ℝ := Real.sqrt G.det/(4*Real.pi) * Phi δ G
def PP (δ : ℝ) (G : Mat) : Mat :=
  of fun i j => Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * (o i * o j/(hs G o)^3)

theorem dot_self_R (z : V) : z ⬝ᵥ z = (R z)^2 := by
  rw [R_sq]; simp [dotProduct, Fin.sum_univ_three]; ring

theorem factor {G : Mat} (hG : G.PosDef) : ∃ B : Mat, B.det ≠ 0 ∧ G = B * Bᵀ ∧ |B.det| = Real.sqrt G.det ∧
    (∀ o, hs G o = R (Bᵀ *ᵥ o)) ∧ (∀ x : V, x ⬝ᵥ (G⁻¹ *ᵥ x) = (R (B⁻¹ *ᵥ x))^2) := by
  obtain ⟨A, hA⟩ : ∃ A : Mat, G = Aᵀ * A := by
    open scoped MatrixOrder in
    obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
    exact ⟨A, by simpa [Matrix.star_eq_conjTranspose] using hA⟩
  have hd : A.det ≠ 0 := by
    intro h; have := hG.det_pos; rw [hA, det_mul, h, mul_zero] at this; exact lt_irrefl _ this
  have hdt : (Aᵀ).det ≠ 0 := by rwa [det_transpose]
  refine ⟨Aᵀ, hdt, by rw [transpose_transpose]; exact hA, ?_, ?_, ?_⟩
  · rw [hA, det_mul, det_transpose, Real.sqrt_mul_self_eq_abs]
  · intro o
    unfold hs
    rw [hA, transpose_transpose, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, dot_self_R,
      Real.sqrt_sq (R_nonneg _)]
  · intro x
    rw [hA, Matrix.mul_inv_rev, ← mulVec_mulVec, dotProduct_mulVec, ← dot_self_R]
    congr 1
    rw [← mulVec_transpose, transpose_nonsing_inv]

theorem EG_eq {G B : Mat} (h : ∀ x : V, x ⬝ᵥ (G⁻¹ *ᵥ x) = (R (B⁻¹ *ᵥ x))^2) : EG G = EB B := by
  ext x
  change x ⬝ᵥ (G⁻¹ *ᵥ x) < 1 ↔ R (B⁻¹ *ᵥ x) < 1
  rw [h, sq_lt_one_iff₀ (R_nonneg _)]

theorem EG_open (G : Mat) : IsOpen (EG G) :=
  isOpen_lt (by unfold mulVec dotProduct; fun_prop) continuous_const

theorem EG_bdd {G : Mat} (hG : G.PosDef) : Bornology.IsBounded (EG G) := by
  obtain ⟨B, hB, -, -, -, h⟩ := factor hG
  rw [EG_eq h]; exact EB_bdd hB

theorem dot_CS (a b : V) : (a ⬝ᵥ b)^2 ≤ (R a)^2*(R b)^2 := by
  rw [R_sq, R_sq]; simp only [dotProduct, Fin.sum_univ_three]
  nlinarith [sq_nonneg (a 0*b 1 - a 1*b 0), sq_nonneg (a 0*b 2 - a 2*b 0), sq_nonneg (a 1*b 2 - a 2*b 1)]

theorem CS {G : Mat} (hG : G.PosDef) (o x : V) : (o ⬝ᵥ x)^2 ≤ (hs G o)^2 * (x ⬝ᵥ (G⁻¹ *ᵥ x)) := by
  obtain ⟨B, hB, -, -, h1, h2⟩ := factor hG
  rw [h1, h2]
  have : o ⬝ᵥ x = (Bᵀ *ᵥ o) ⬝ᵥ (B⁻¹ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB), transpose_one, one_mulVec]
  rw [this]; exact dot_CS _ _

theorem hs_lower {G : Mat} (hG : G.PosDef) : ∃ c, 0 < c ∧ ∀ o : V, c * R o ≤ hs G o := by
  obtain ⟨B, hB, -, -, h1, -⟩ := factor hG
  obtain ⟨c, hc, h⟩ := mat_lower (B := Bᵀ) (by rwa [det_transpose])
  exact ⟨c, hc, fun o => by rw [h1]; exact h o⟩

theorem hs_pos {G : Mat} (hG : G.PosDef) {o : V} (h : o ≠ 0) : 0 < hs G o := by
  obtain ⟨c, hc, hl⟩ := hs_lower hG
  exact lt_of_lt_of_le (mul_pos hc (Pole.rpos h)) (hl o)

theorem hs_meas (G : Mat) : Measurable (hs G) := by
  have : Continuous (hs G) := by unfold hs mulVec dotProduct; fun_prop
  exact this.measurable

/-- weighted integrals over directions -/
theorem hs_int {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) {f : V → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ o, |f o| ≤ C * (1/hs G o)) : Integrable fun o => wt δ o * f o := by
  obtain ⟨B, hB, -, -, h1, -⟩ := factor hG
  exact wt_int hδ hB hf.aestronglyMeasurable (C := C) (fun o => by rw [← h1]; exact hC o)

theorem Phi_int {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) :
    Integrable fun o => wt δ o * (1/hs G o) :=
  hs_int hδ hG ((hs_meas G).const_div 1) (C := 1) (fun o => by
    rw [one_mul, abs_of_nonneg]; exact one_div_nonneg.mpr (Real.sqrt_nonneg _))

theorem coord_int {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (i j : Fin 3) :
    Integrable fun o => wt δ o * (o i * o j/(hs G o)^3) := by
  obtain ⟨c, hc, hl⟩ := hs_lower hG
  refine hs_int hδ hG (((measurable_pi_apply i).mul (measurable_pi_apply j)).div ((hs_meas G).pow_const 3))
    (C := 1/c^2) (fun o => ?_)
  have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
  rcases eq_or_ne o 0 with rfl | ho
  · simp; positivity
  · have hp := hs_pos hG ho
    have hr := R_nonneg o
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hp 3)]
    have : |o i| * |o j| ≤ R o * R o := by
      gcongr
      · exact coord_le_R o i
      · exact coord_le_R o j
    have h2 : (c*R o)^2 ≤ (hs G o)^2 := by gcongr; exact hl o
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : |o i| * |o j| * c^2 ≤ (hs G o)^2 := by
      calc |o i| * |o j| * c^2 ≤ R o * R o * c^2 := by gcongr
        _ = (c*R o)^2 := by ring
        _ ≤ _ := h2
    calc |o i| * |o j| * (c^2*hs G o) = (|o i| * |o j| * c^2)*hs G o := by ring
      _ ≤ (hs G o)^2*hs G o := by gcongr
      _ = _ := by ring

theorem PP_dot {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    x ⬝ᵥ (PP δ G *ᵥ x) = Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * ((o ⬝ᵥ x)^2/(hs G o)^3) := by
  have e : ∀ o : V, wt δ o * ((o ⬝ᵥ x)^2/(hs G o)^3) =
      ∑ i, ∑ j, x i * x j * (wt δ o * (o i * o j/(hs G o)^3)) := by
    intro o; simp only [dotProduct, Fin.sum_univ_three]; ring
  simp only [e]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (coord_int hδ hG i j).const_mul _))]
  simp only [integral_finsetSum _ (fun j _ => (coord_int hδ hG _ j).const_mul _), integral_const_mul]
  simp only [PP, mulVec, dotProduct, of_apply, Fin.sum_univ_three]
  ring

theorem dot_int {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    Integrable fun o => wt δ o * ((o ⬝ᵥ x)^2/(hs G o)^3) := by
  have e : ∀ o : V, wt δ o * ((o ⬝ᵥ x)^2/(hs G o)^3) =
      ∑ i, ∑ j, x i * x j * (wt δ o * (o i * o j/(hs G o)^3)) := by
    intro o; simp only [dotProduct, Fin.sum_univ_three]; ring
  simp only [e]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => (coord_int hδ hG i j).const_mul _))

theorem cut_int {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    Integrable fun o => wt δ o * (1/hs G o * cut (o ⬝ᵥ x/hs G o)) := by
  refine hs_int hδ hG (((hs_meas G).const_div 1).mul (cut_cont.measurable.comp
    ((show Continuous fun o : V => o ⬝ᵥ x by unfold dotProduct; fun_prop).measurable.div (hs_meas G)))) (C := 1) (fun o => ?_)
  have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
  rw [abs_of_nonneg (mul_nonneg (by positivity) (cut_nonneg _)), one_mul]
  exact mul_le_of_le_one_right (by positivity) (cut_le _)

theorem EG_formula {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    conv (chi (EG G)) (kap δ) x =
      Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * (1/hs G o * cut (o ⬝ᵥ x/hs G o)) := by
  obtain ⟨B, hB, -, hd, h1, h2⟩ := factor hG
  rw [EG_eq h2, ell_formula hδ hB x, hd]
  simp only [h1]

theorem EG_quad {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    tau δ G - x ⬝ᵥ (PP δ G *ᵥ x) =
      Real.sqrt G.det/(4*Real.pi) * ∫ o : V, wt δ o * (1/hs G o * (1 - (o ⬝ᵥ x/hs G o)^2)) := by
  rw [PP_dot hδ hG, tau, Phi, ← mul_sub, ← integral_sub (Phi_int hδ hG) (dot_int hδ hG x)]
  congr 2; ext o
  have : (1/hs G o * (1 - (o ⬝ᵥ x/hs G o)^2)) = 1/hs G o - (o ⬝ᵥ x)^2/(hs G o)^3 := by
    rw [mul_sub, mul_one, div_pow, div_mul_div_comm, one_mul]; congr 2; ring
  rw [this]; ring

theorem EG_ge {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (x : V) :
    tau δ G - x ⬝ᵥ (PP δ G *ᵥ x) ≤ conv (chi (EG G)) (kap δ) x := by
  have hp := Real.pi_pos
  rw [EG_quad hδ hG, EG_formula hδ hG]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have i1 : Integrable fun o => wt δ o * (1/hs G o * (1 - (o ⬝ᵥ x/hs G o)^2)) := by
    refine ((Phi_int hδ hG).sub (dot_int hδ hG x)).congr (Eventually.of_forall fun o => ?_)
    simp only [Pi.sub_apply]
    have : (1/hs G o * (1 - (o ⬝ᵥ x/hs G o)^2)) = 1/hs G o - (o ⬝ᵥ x)^2/(hs G o)^3 := by
      rw [mul_sub, mul_one, div_pow, div_mul_div_comm, one_mul]; congr 2; ring
    rw [this]; ring
  refine integral_mono i1 (cut_int hδ hG x) fun o => ?_
  have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) (wt_nonneg hδ o)

theorem EG_in {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) {x : V} (hx : x ⬝ᵥ (G⁻¹ *ᵥ x) ≤ 1) :
    conv (chi (EG G)) (kap δ) x = tau δ G - x ⬝ᵥ (PP δ G *ᵥ x) := by
  rw [EG_quad hδ hG, EG_formula hδ hG]
  congr 1; apply integral_congr_ae
  filter_upwards [(volume : Measure V).ae_ne 0] with o ho
  have hp := hs_pos hG ho
  have h1 : (o ⬝ᵥ x/hs G o)^2 ≤ 1 := by
    rw [div_pow, div_le_one (by positivity)]
    exact (CS hG o x).trans (mul_le_of_le_one_right (by positivity) hx)
  unfold cut; rw [max_eq_right (by linarith)]

theorem TT_kap {c : ℝ} (hc : c ≠ 0) (ρ : V → ℝ) (x : V) : TT c ρ x = conv ρ (kap (-1/(2*c))) x := by
  unfold TT Pole.conv
  rw [← integral_div]; congr 1; ext y
  have hp := Real.pi_pos
  unfold Pole.k Pole.h2 Pole.n kap
  rcases eq_or_ne (R (x-y)) 0 with h | h
  · simp [h]
  · field_simp; ring

theorem f_kap : (fun z => -Pole.n z) = kap 0 := by
  ext z; unfold Pole.n kap; have hp := Real.pi_pos
  rcases eq_or_ne (R z) 0 with h | h
  · simp [h]
  · field_simp; ring

end OpenRange
