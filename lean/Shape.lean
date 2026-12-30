import GapField

/-! Semi-axes of the enclosing ellipsoid, and their relation to the diameter and the volume. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal
noncomputable section
namespace OpenRange
open Pole (R)
open JohnV4 (Certificate FieldData shift openQuad closedQuad normSq)
attribute [local instance] Certificate.fi Certificate.ne

/-- Orthogonal diagonalisation of `G`; the semi-axes of `{x | x·G⁻¹x < 1}` are `√(l j)`. -/
structure Axes (G H : M) where
  U : M
  l : Fin 3 → ℝ
  pos : ∀ j, 0 < l j
  left : Uᵀ * U = 1
  right : U * Uᵀ = 1
  eqG : G = U * diagonal l * Uᵀ
  eqH : H = U * diagonal (fun j => (l j)⁻¹) * Uᵀ

theorem axes {G H : M} (hG : G.PosDef) (hi : H * G = 1) : Nonempty (Axes G H) := by
  let U : M := (hG.isHermitian.eigenvectorUnitary : M)
  let l := hG.isHermitian.eigenvalues
  have hl : ∀ j, 0 < l j := hG.eigenvalues_pos
  have h1 : Uᵀ * U = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have h2 : U * Uᵀ = 1 := by
    simpa [star_eq_conjTranspose] using Unitary.coe_mul_star_self hG.isHermitian.eigenvectorUnitary
  have h3 : G = U * diagonal l * Uᵀ := by
    have := hG.isHermitian.spectral_theorem
    simpa [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, Function.comp_def] using this
  have h4 : G * (U * diagonal (fun j => (l j)⁻¹) * Uᵀ) = 1 := by
    have hd : diagonal l * diagonal (fun j => (l j)⁻¹) = (1 : M) := by
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1; ext j; exact mul_inv_cancel₀ (hl j).ne'
    calc G * (U * diagonal (fun j => (l j)⁻¹) * Uᵀ)
        = U * (diagonal l * ((Uᵀ * U) * diagonal (fun j => (l j)⁻¹))) * Uᵀ := by
          rw [h3]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.one_mul, hd, Matrix.mul_one, h2]
  refine ⟨⟨U, l, hl, h1, h2, h3, ?_⟩⟩
  calc H = H * (G * (U * diagonal (fun j => (l j)⁻¹) * Uᵀ)) := by rw [h4, Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc, hi, Matrix.one_mul]

namespace Axes
variable {G H : M} (X : Axes G H)

def co (z : V) : V := X.Uᵀ *ᵥ z

theorem R_eq (z : V) : (R z)^2 = ∑ j, (X.co z j)^2 := by
  have h := JohnV4.gram X.Uᵀ z
  rw [transpose_transpose, X.right, one_mulVec] at h
  rw [R_sq]
  simp only [normSq, dotProduct, Fin.sum_univ_three] at h
  simp only [Fin.sum_univ_three]
  unfold co
  nlinarith

theorem form (l : Fin 3 → ℝ) (z : V) :
    z ⬝ᵥ ((X.U * diagonal l * X.Uᵀ) *ᵥ z) = ∑ j, l j * (X.co z j)^2 := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun j _ => by unfold co; ring

theorem Q_eq (z : V) : Q H z = ∑ j, (l X j)⁻¹ * (X.co z j)^2 := by
  unfold Q
  conv_lhs => rw [X.eqH]
  exact X.form _ z

theorem trace_eq : G 0 0 + G 1 1 + G 2 2 = ∑ j, X.l j := by
  have h : G.trace = ∑ j, X.l j := by
    conv_lhs => rw [X.eqG]
    rw [trace_mul_comm, ← Matrix.mul_assoc, X.left, Matrix.one_mul, trace_diagonal]
  rw [← h, trace_fin_three]

theorem det_eq : G.det = ∏ j, X.l j := by
  have h : X.U.det * X.Uᵀ.det = 1 := by rw [← det_mul, X.right, det_one]
  conv_lhs => rw [X.eqG]
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, h, one_mul]

theorem diag_eq (k : Fin 3) : G k k = ∑ j, X.l j * (X.co (Pi.single k 1) j)^2 := by
  rw [← X.form, ← X.eqG]
  simp [Matrix.col_apply]

theorem unit (k : Fin 3) : ∑ j, (X.co (Pi.single k 1) j)^2 = 1 := by
  rw [← X.R_eq, R_sq]
  fin_cases k <;> simp

theorem diag_le {A : ℝ} (hA : ∀ j, X.l j ≤ A) (k : Fin 3) : G k k ≤ A := by
  rw [X.diag_eq]
  calc _ ≤ ∑ j, A * (X.co (Pi.single k 1) j)^2 := by gcongr with j; exact hA j
    _ = A := by rw [← Finset.mul_sum, X.unit, mul_one]

theorem le_diag {S : ℝ} (hS : ∀ j, S ≤ X.l j) (k : Fin 3) : S ≤ G k k := by
  rw [X.diag_eq]
  calc S = ∑ j, S * (X.co (Pi.single k 1) j)^2 := by rw [← Finset.mul_sum, X.unit, mul_one]
    _ ≤ _ := by gcongr with j; exact hS j

theorem small {S : ℝ} (hS : ∀ j, S ≤ X.l j) (z : V) : S * Q H z ≤ (R z)^2 := by
  rw [X.R_eq, X.Q_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : S * (X.l j)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]; exact (div_le_one (X.pos j)).mpr (hS j)
  nlinarith [sq_nonneg (X.co z j)]

theorem large {A : ℝ} (hA : ∀ j, X.l j ≤ A) (z : V) : (R z)^2 ≤ A * Q H z := by
  rw [X.R_eq, X.Q_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have : 1 ≤ A * (X.l j)⁻¹ := by
    rw [← div_eq_mul_inv]; exact (one_le_div (X.pos j)).mpr (hA j)
  nlinarith [sq_nonneg (X.co z j)]

end Axes

theorem ell_vol {H : M} (hp : H.PosDef) :
    volume (V4.ell H) = ENNReal.ofReal (4*Real.pi/3 * Real.sqrt (H.det)⁻¹) := by
  open scoped MatrixOrder in
  obtain ⟨A,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have eq : H = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using he
  have hd : H.det = A.det^2 := by rw [eq, det_mul, det_transpose, sq]
  have ha : A.det ≠ 0 := by
    intro hn
    have hz := hp.det_pos
    rw [hd, hn] at hz
    norm_num at hz
  let D := {x : V | R x < 1}
  have hD : MeasurableSet D := measurableSet_lt R_meas measurable_const
  have hs : V4.ell H = (toLin' A) ⁻¹' D := by
    ext y
    have h1 : y ⬝ᵥ (H *ᵥ y) = (R (A *ᵥ y))^2 := by
      rw [eq, JohnV4.gram, R_sq]
      simp only [normSq, dotProduct, Fin.sum_univ_three]; ring
    change y ⬝ᵥ (H *ᵥ y) < 1 ↔ R (A *ᵥ y) < 1
    rw [h1, sq_lt_one_iff₀ (R_nonneg _)]
  have hl : Measurable (toLin' A) := (JohnV4.mvCont A).measurable
  rw [hs, ← Measure.map_apply hl hD, Real.map_matrix_volume_pi_eq_smul_volume_pi ha,
    _root_.smul_apply, ball, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _)]
  congr 1
  rw [hd, ← inv_pow, Real.sqrt_sq_eq_abs, mul_comm]

/-- The Euclidean diameter. -/
def eDiam (Ω : Set V) : ℝ := Metric.diam ((WithLp.toLp 2 : V → EuclideanSpace ℝ (Fin 3)) '' Ω)

theorem R_dist (x y : V) :
    R (x-y) = dist (WithLp.toLp 2 x : EuclideanSpace ℝ (Fin 3)) (WithLp.toLp 2 y) := by
  rw [EuclideanSpace.dist_eq]
  simp [R, Real.dist_eq, sq_abs]

theorem R_le_diam {Ω : Set V} (hb : Bornology.IsBounded Ω) {x y : V}
    (hx : x ∈ closure Ω) (hy : y ∈ closure Ω) : R (x-y) ≤ eDiam Ω := by
  have hc : Continuous (WithLp.toLp 2 : V → EuclideanSpace ℝ (Fin 3)) :=
    PiLp.continuous_toLp 2 _
  have hB : Bornology.IsBounded ((WithLp.toLp 2 : V → EuclideanSpace ℝ (Fin 3)) '' closure Ω) :=
    (hb.isCompact_closure.image hc).isBounded
  rw [R_dist, eDiam, ← Metric.diam_closure]
  have hsub := image_closure_subset_closure_image hc (s := Ω)
  have hb' : Bornology.IsBounded (closure ((WithLp.toLp 2 : V → EuclideanSpace ℝ (Fin 3)) '' Ω)) :=
    (hB.subset (image_mono subset_closure)).closure
  exact Metric.dist_le_diam_of_mem hb' (hsub ⟨x, hx, rfl⟩) (hsub ⟨y, hy, rfl⟩)

/-- Two contact points are far apart in the direction of each axis. -/
theorem spread {Ω : Set V} (hb : Bornology.IsBounded Ω) (D : Certificate Ω)
    (X : Axes D.G D.H) (k : Fin 3) : 4/3 * X.l k ≤ (eDiam Ω)^2 := by
  let x : D.I → ℝ := fun i => X.co (D.p i) k
  have h0 : ∑ i, D.w i * x i = 0 := by
    have e (i) : D.w i * x i = ∑ j, X.U j k * (D.w i * D.p i j) := by
      simp only [x, Axes.co, mulVec, dotProduct, transpose_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [e]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, D.first, mul_zero, Finset.sum_const_zero]
  have h2 : ∑ i, D.w i * (x i)^2 = X.l k / 3 := by
    have e (i) : D.w i * (x i)^2 = ∑ j, ∑ m, X.U j k * X.U m k * (D.w i * (D.p i j * D.p i m)) := by
      simp only [x, Axes.co, mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
      ring
    simp only [e]
    rw [Finset.sum_comm]
    have e2 (j) : ∑ i, ∑ m, X.U j k * X.U m k * (D.w i * (D.p i j * D.p i m)) =
        ∑ m, X.U j k * X.U m k * (D.G j m / 3) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, D.second]
    simp only [e2]
    have h3 : (X.Uᵀ * D.G * X.U) k k = X.l k := by
      have : X.Uᵀ * D.G * X.U = diagonal X.l := by
        refine (congrArg (fun T : M => X.Uᵀ * T * X.U) X.eqG).trans ?_
        calc X.Uᵀ * (X.U * diagonal X.l * X.Uᵀ) * X.U
            = (X.Uᵀ * X.U) * diagonal X.l * (X.Uᵀ * X.U) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [X.left, Matrix.one_mul, Matrix.mul_one]
      rw [this, diagonal_apply_eq]
    rw [← h3]
    simp only [Matrix.mul_apply, transpose_apply, Fin.sum_univ_three]
    ring
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  obtain ⟨b, -, hbm⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
  have h3 : 0 ≤ ∑ i, D.w i * ((x a - x i) * (x i - x b)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (D.positive i).le
      (mul_nonneg (sub_nonneg.mpr (ha i (Finset.mem_univ _)))
        (sub_nonneg.mpr (hbm i (Finset.mem_univ _))))
  have h4 : ∑ i, D.w i * ((x a - x i) * (x i - x b)) = - X.l k/3 - x a * x b := by
    have e (i) : D.w i * ((x a - x i) * (x i - x b)) =
        (x a + x b) * (D.w i * x i) - D.w i * (x i)^2 - x a * x b * D.w i := by ring
    simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, h0, h2, D.total]
    ring
  rw [h4] at h3
  have h5 : 4/3 * X.l k ≤ (x a - x b)^2 := by nlinarith [sq_nonneg (x a + x b)]
  have h6 : (x a - x b)^2 ≤ (R (D.p a - D.p b))^2 := by
    rw [X.R_eq]
    have : x a - x b = X.co (D.p a - D.p b) k := by simp [x, Axes.co, mulVec_sub]
    rw [this]
    exact Finset.single_le_sum (f := fun j => (X.co (D.p a - D.p b) j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ k)
  have h7 : R (D.p a - D.p b) ≤ eDiam Ω := by
    have := R_le_diam hb (D.boundary a).1 (D.boundary b).1
    rwa [add_sub_add_right_eq_sub] at this
  exact h5.trans (h6.trans (pow_le_pow_left₀ (R_nonneg _) h7 2))

end OpenRange
