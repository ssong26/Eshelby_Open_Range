import Cone
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Averages over a family of scaled bumps, for the operator `∑ a_j ∂_j²` with `a_j > 0`.
    These replace the mean value property and the Liouville theorem in three dimensions. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- Test functions. -/
structure Test (φ : V → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  cpt : HasCompactSupport φ

def pd (j : Fin 3) (φ : V → ℝ) (x : V) : ℝ := fderiv ℝ φ x (Pi.single j 1)

theorem Test.pd {φ : V → ℝ} (h : Test φ) (j : Fin 3) : Test (pd j φ) :=
  ⟨(h.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
   (h.cpt.fderiv ℝ).comp_left (g := fun L : V →L[ℝ] ℝ => L (Pi.single j 1)) (by simp)⟩

theorem Test.integrable {φ : V → ℝ} (h : Test φ) : Integrable φ :=
  h.smooth.continuous.integrable_of_hasCompactSupport h.cpt

/-- `∑ a_j ∂_j²`. -/
def El (a : V) (φ : V → ℝ) (x : V) : ℝ := ∑ j, a j * pd j (pd j φ) x

theorem Test.el {φ : V → ℝ} (h : Test φ) (a : V) : Continuous (El a φ) ∧ HasCompactSupport (El a φ) := by
  constructor
  · unfold El
    exact continuous_finsetSum _ fun j _ => continuous_const.mul ((h.pd j).pd j).smooth.continuous
  · have : El a φ = fun x => (fun v : V => ∑ j, a j * v j) (fun j => OpenRange.pd j (OpenRange.pd j φ) x) := rfl
    have hc : ∀ j, HasCompactSupport (fun x => a j * OpenRange.pd j (OpenRange.pd j φ) x) :=
      fun j => ((h.pd j).pd j).cpt.mul_left
    unfold El
    simp only [Fin.sum_univ_three]
    exact ((hc 0).add (hc 1)).add (hc 2)

/-- translate and scale -/
def tr (φ : V → ℝ) (r : ℝ) (x z : V) : ℝ := φ (r⁻¹ • (z - x))

theorem Test.tr {φ : V → ℝ} (h : Test φ) {r : ℝ} (hr : r ≠ 0) (x : V) : Test (tr φ r x) := by
  have hs : ContDiff ℝ ∞ (fun z : V => r⁻¹ • (z - x)) :=
    (contDiff_id.sub contDiff_const).const_smul r⁻¹
  refine ⟨h.smooth.comp hs, ?_⟩
  let e : V ≃ₜ V := (Homeomorph.subRight x).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr))
  exact h.cpt.comp_homeomorph e

theorem pd_tr {φ : V → ℝ} (h : ContDiff ℝ ∞ φ) (r : ℝ) (x : V) (j : Fin 3) (z : V) :
    pd j (tr φ r x) z = r⁻¹ * tr (pd j φ) r x z := by
  have h1 : HasFDerivAt (fun z : V => r⁻¹ • (z - x)) (r⁻¹ • ContinuousLinearMap.id ℝ V) z :=
    ((hasFDerivAt_id z).sub_const x).const_smul r⁻¹
  have h2 := ((h.differentiable (by simp)) (r⁻¹ • (z - x))).hasFDerivAt.comp z h1
  unfold pd tr
  rw [show (fun z => φ (r⁻¹ • (z - x))) = φ ∘ fun z => r⁻¹ • (z - x) from rfl, h2.fderiv]
  simp

theorem el_tr {φ : V → ℝ} (h : Test φ) (a : V) {r : ℝ} (x z : V) :
    El a (tr φ r x) z = r⁻¹^2 * tr (El a φ) r x z := by
  unfold El
  rw [show tr (fun x => ∑ j, a j * pd j (pd j φ) x) r x z =
    ∑ j, a j * tr (pd j (pd j φ)) r x z from rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : pd j (tr φ r x) = fun z => r⁻¹ * tr (pd j φ) r x z :=
    funext fun z => pd_tr h.smooth r x j z
  have h2 : pd j (fun z => r⁻¹ * tr (pd j φ) r x z) z = r⁻¹ * pd j (tr (pd j φ) r x) z := by
    unfold pd
    have hd : DifferentiableAt ℝ (tr (fun x => fderiv ℝ φ x (Pi.single j 1)) r x) z := by
      by_cases hr : r = 0
      · subst hr; unfold tr; simp
      · exact (((h.pd j).tr hr x).smooth.differentiable (by simp)) z
    rw [fderiv_const_mul hd]; simp
  rw [e, h2, pd_tr (h.pd j).smooth]
  ring

/-! ### The bump -/
def G (s : ℝ) : ℝ := -expNegInvGlue (1 - s)
theorem G_smooth : ContDiff ℝ ∞ G := by
  unfold G
  exact (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)).neg
theorem G_zero {s : ℝ} (h : 1 ≤ s) : G s = 0 := by
  simp [G, expNegInvGlue.zero_of_nonpos (show 1 - s ≤ 0 by linarith)]
theorem dG_nonneg (s : ℝ) : 0 ≤ deriv G s := by
  apply Monotone.deriv_nonneg
  intro x y h
  have : Monotone expNegInvGlue := by
    intro u v h
    unfold expNegInvGlue
    split_ifs with h1 h2 h2
    · exact le_rfl
    · positivity
    · linarith
    · push Not at h1 h2
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (inv_anti₀ h1 h)
  exact neg_le_neg (this (by linarith))
theorem dG_zero {s : ℝ} (h : 1 < s) : deriv G s = 0 := by
  have : G =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds h] with t ht using G_zero ht.le
  rw [this.deriv_eq]; simp
theorem dG_smooth : ContDiff ℝ ∞ (deriv G) :=
  ((contDiff_infty_iff_deriv (f := G)).mp G_smooth).2

/-- `x · a⁻¹ x`. -/
def qa (a x : V) : ℝ := ∑ j, (x j)^2/a j
theorem qa_smooth (a : V) : ContDiff ℝ ∞ (qa a) := by
  unfold qa
  exact ContDiff.sum fun j _ => by
    have : ContDiff ℝ ∞ (fun x : V => x j) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff
    exact (this.pow 2).div_const _

def Psi (a x : V) : ℝ := G (qa a x)/2
def eta (a x : V) : ℝ := deriv G (qa a x)

theorem qa_cpt {a : V} (ha : ∀ j, 0 < a j) : IsCompact {x : V | qa a x ≤ 1} := by
  refine (isCompact_Icc (a := fun j => -Real.sqrt (a j)) (b := fun j => Real.sqrt (a j))).of_isClosed_subset
    (isClosed_le (qa_smooth a).continuous continuous_const) ?_
  intro x hx
  have hj (j) : (x j)^2 ≤ a j := by
    have : (x j)^2/a j ≤ qa a x :=
      Finset.single_le_sum (f := fun j => (x j)^2/a j)
        (fun i _ => div_nonneg (sq_nonneg _) (ha i).le) (Finset.mem_univ j)
    have h2 := (this.trans hx)
    rwa [div_le_one (ha j)] at h2
  exact ⟨fun j => (Real.abs_le_sqrt (hj j) |> abs_le.mp).1,
    fun j => (Real.abs_le_sqrt (hj j) |> abs_le.mp).2⟩

theorem Psi_test {a : V} (ha : ∀ j, 0 < a j) : Test (Psi a) := by
  refine ⟨(G_smooth.comp (qa_smooth a)).div_const 2, HasCompactSupport.intro (qa_cpt ha) ?_⟩
  intro x hx
  have : 1 < qa a x := not_le.mp hx
  simp [Psi, G_zero this.le]

theorem eta_test {a : V} (ha : ∀ j, 0 < a j) : Test (eta a) := by
  refine ⟨dG_smooth.comp (qa_smooth a), HasCompactSupport.intro (qa_cpt ha) ?_⟩
  intro x hx
  exact dG_zero (not_le.mp hx)

theorem eta_nonneg (a x : V) : 0 ≤ eta a x := dG_nonneg _

theorem pd_Psi {a : V} (j : Fin 3) (x : V) : pd j (Psi a) x = x j / a j * eta a x := by
  have hq : HasFDerivAt (qa a) (∑ i, (2 * x i / a i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i) x := by
    unfold qa
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).hasFDerivAt (x := x)).pow 2
    have h2 := h.mul_const (a i)⁻¹
    refine h2.congr_fderiv ?_
    ext v
    simp
    ring
  have hG : HasDerivAt G (deriv G (qa a x)) (qa a x) :=
    (G_smooth.differentiable (by simp) _).hasDerivAt
  have h := (hG.comp_hasFDerivAt x hq).mul_const (2:ℝ)⁻¹
  unfold pd
  rw [show Psi a = fun y => (G ∘ qa a) y * (2:ℝ)⁻¹ from funext fun y => by simp [Psi, div_eq_mul_inv]]
  rw [h.fderiv]
  simp [Finset.sum_apply, Pi.single_apply, eta]
  ring

theorem el_Psi {a : V} (ha : ∀ j, 0 < a j) (x : V) :
    El a (Psi a) x = 3 * eta a x + ∑ j, x j * pd j (eta a) x := by
  have h (j) : a j * pd j (pd j (Psi a)) x = eta a x + x j * pd j (eta a) x := by
    have e : pd j (Psi a) = fun y => (a j)⁻¹ * (y j * eta a y) :=
      funext fun y => by rw [pd_Psi]; ring
    have h1 : HasFDerivAt (fun y : V => y j) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
    have h2 := ((eta_test ha).smooth.differentiable (by simp) x).hasFDerivAt
    have h3 : HasFDerivAt (fun y : V => (a j)⁻¹ * (y j * eta a y)) _ x :=
      (h1.mul h2).const_mul (a j)⁻¹
    rw [e]
    have : pd j (fun y : V => (a j)⁻¹ * (y j * eta a y)) x =
        (a j)⁻¹ * (x j * pd j (eta a) x + eta a x) := by
      unfold pd
      rw [h3.fderiv]
      simp
      ring
    rw [this, ← mul_assoc, mul_inv_cancel₀ (ha j).ne', one_mul]
    ring
  unfold El
  simp only [h, Finset.sum_add_distrib]
  simp

/-- weighted average of `f` over the scaled bump -/
def W (a : V) (f : V → ℝ) (x : V) (r : ℝ) : ℝ := ∫ z, f z * (r⁻¹^3 * tr (eta a) r x z)

theorem kernel_deriv {a : V} (ha : ∀ j, 0 < a j) (x z : V) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r => r⁻¹^3 * tr (eta a) r x z)
      (-(r⁻¹^4 * tr (El a (Psi a)) r x z)) r := by
  have h1 : HasDerivAt (fun r : ℝ => r⁻¹) (-(r^2)⁻¹) r := hasDerivAt_inv hr.ne'
  have h2 : HasDerivAt (fun r : ℝ => r⁻¹ • (z - x)) ((-(r^2)⁻¹) • (z - x)) r := h1.smul_const _
  have h3 := ((eta_test ha).smooth.differentiable (by simp) (r⁻¹ • (z-x))).hasFDerivAt.comp_hasDerivAt r h2
  have h4 : HasDerivAt (fun r => r⁻¹^3 * tr (eta a) r x z) _ r := (h1.pow 3).mul h3
  refine h4.congr_deriv ?_
  unfold tr
  rw [el_Psi ha]
  have hs : fderiv ℝ (eta a) (r⁻¹ • (z-x)) ((-(r^2)⁻¹) • (z - x)) =
      -r⁻¹ * ∑ j, (r⁻¹ • (z-x)) j * pd j (eta a) (r⁻¹ • (z-x)) := by
    have hv : (-(r^2)⁻¹) • (z - x) = -r⁻¹ • ∑ j, (r⁻¹ • (z-x)) j • (Pi.single j 1 : V) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
      ring
    rw [hv, map_smul, map_sum]
    simp only [map_smul, smul_eq_mul, pd]
  rw [hs]
  simp only [Pi.pow_apply]
  push_cast
  ring

theorem compact_bound {φ : V → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧ ∀ z, |φ z| ≤ C ∧ (B < ‖z‖ → φ z = 0) := by
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨B, hB⟩ := hs.isCompact.isBounded.subset_closedBall 0
  refine ⟨C, max B 0, (norm_nonneg _).trans (hC 0), le_max_right _ _, fun z => ⟨hC z, fun h => ?_⟩⟩
  by_contra hz
  have := hB (subset_tsupport φ hz)
  rw [mem_closedBall_zero_iff] at this
  exact absurd h (not_lt.mpr (this.trans (le_max_left _ _)))

theorem mul_tr_integrable {f φ : V → ℝ} (hf : LocallyIntegrable f volume) (hc : Continuous φ)
    (hs : HasCompactSupport φ) : Integrable (fun z => f z * φ z) := by
  simpa [smul_eq_mul, mul_comm] using hf.integrable_smul_left_of_hasCompactSupport hc hs

theorem W_deriv {a : V} (ha : ∀ j, 0 < a j) {f : V → ℝ} (hf : LocallyIntegrable f volume)
    (x : V) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (W a f x) (-(r⁻¹^2 * ∫ z, f z * El a (tr (Psi a) r x) z)) r := by
  obtain ⟨hEc, hEs⟩ := (Psi_test ha).el a
  obtain ⟨C, B, hC, hB, hbd⟩ := compact_bound hEc hEs
  let K := Metric.closedBall x (3*r/2*B)
  have hK : IsCompact K := isCompact_closedBall _ _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := r)
    (s := Metric.ball r (r/2))
    (F := fun r z => f z * (r⁻¹^3 * tr (eta a) r x z))
    (F' := fun r z => f z * (-(r⁻¹^4 * tr (El a (Psi a)) r x z)))
    (bound := K.indicator fun z => |f z| * ((2/r)^4*C))
    (Metric.ball_mem_nhds r (by positivity))
    (by
      filter_upwards [eventually_gt_nhds hr] with t ht
      have h := (eta_test ha).tr ht.ne' x
      exact (mul_tr_integrable hf (h.smooth.continuous.const_mul (t⁻¹^3)) h.cpt.mul_left).aestronglyMeasurable)
    (by
      have h := (eta_test ha).tr hr.ne' x
      exact mul_tr_integrable hf (h.smooth.continuous.const_mul (r⁻¹^3)) h.cpt.mul_left)
    (by
      apply hf.aestronglyMeasurable.mul
      apply Continuous.aestronglyMeasurable
      have : Continuous (tr (El a (Psi a)) r x) := by unfold tr; fun_prop
      exact (this.const_mul _).neg)
    (by
      refine Eventually.of_forall fun z t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      have ht0 : 0 < t := by linarith
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
        gcongr
        · rw [abs_of_nonneg (by positivity)]
          gcongr
          rw [inv_le_comm₀ ht0 (by positivity)]
          rw [inv_div]; linarith
        · exact (hbd _).1
      · rw [indicator_of_notMem hz]
        have : tr (El a (Psi a)) t x z = 0 := by
          apply (hbd _).2
          rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ht0, inv_mul_eq_div,
            lt_div_iff₀ ht0]
          have h1 : 3*r/2*B < ‖z - x‖ := by
            rw [← dist_eq_norm]; exact not_le.mp hz
          nlinarith
        simp [this])
    (by
      have h1 := (hf.integrableOn_isCompact hK).norm.mul_const ((2/r)^4*C)
      exact (integrable_indicator_iff hK.measurableSet).mpr h1)
    (by
      refine Eventually.of_forall fun z t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
      exact (kernel_deriv ha x z (by linarith)).const_mul (f z))
  refine key.2.congr_deriv ?_
  rw [← integral_const_mul, ← integral_neg]
  congr 1; ext z
  rw [el_tr (Psi_test ha)]
  ring

/-- change of variables -/
theorem W_eq (a : V) (f : V → ℝ) (x : V) {r : ℝ} (hr : 0 < r) :
    W a f x r = ∫ y, f (x + r • y) * eta a y := by
  have h := Measure.integral_comp_smul (volume : Measure V)
    (fun z => f (x + z) * (r⁻¹^3 * eta a (r⁻¹ • z))) r
  have h2 : ∫ z, f (x + z) * (r⁻¹^3 * eta a (r⁻¹ • z)) = W a f x r := by
    rw [← integral_sub_right_eq_self _ x]
    unfold W tr
    congr 1; ext z; simp
  rw [h2] at h
  have h3 : (fun y => f (x + r • y) * (r⁻¹^3 * eta a (r⁻¹ • r • y))) =
      fun y => r⁻¹^3 * (f (x + r • y) * eta a y) := by
    ext y; rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; ring
  simp only [h3, integral_const_mul] at h
  have hd : Module.finrank ℝ V = 3 := by simp
  rw [hd, abs_of_pos (by positivity), smul_eq_mul, ← inv_pow] at h
  exact (mul_left_cancel₀ (by positivity) h).symm

def Z (a : V) : ℝ := ∫ y, eta a y

theorem eta_zero_ne {a : V} : eta a 0 ≠ 0 := by
  have hG : G =ᶠ[𝓝 0] fun s => -Real.exp (-(1-s)⁻¹) := by
    filter_upwards [eventually_lt_nhds (show (0:ℝ) < 1 by norm_num)] with s hs
    simp [G, expNegInvGlue, not_le.mpr (show 0 < 1 - s by linarith)]
  have hd : HasDerivAt (fun s : ℝ => -Real.exp (-(1-s)⁻¹)) (Real.exp (-1)) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
    have h2 := ((h1.inv (by norm_num)).neg.exp).neg
    convert h2 using 1
    norm_num
  have : qa a 0 = 0 := by simp [qa]
  unfold eta
  rw [this, hG.deriv_eq, hd.deriv]
  exact (Real.exp_pos _).ne'

theorem Z_pos {a : V} (ha : ∀ j, 0 < a j) : 0 < Z a := by
  have h := eta_test ha
  have h0 : eta a 0 ≠ 0 := eta_zero_ne
  exact h.smooth.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero h.cpt
    (fun x => eta_nonneg a x) h0

theorem W_const {a : V} (ha : ∀ j, 0 < a j) {f : V → ℝ} (hf : LocallyIntegrable f volume)
    (h : ∀ φ, Test φ → ∫ z, f z * El a φ z = 0) (x : V) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    W a f x r = W a f x s := by
  have hd : ∀ t ∈ Ioi (0:ℝ), HasDerivAt (W a f x) 0 t := by
    intro t ht
    have := W_deriv ha hf x ht
    rwa [h _ ((Psi_test ha).tr (ne_of_gt ht) x), mul_zero, neg_zero] at this
  exact (convex_Ioi (0:ℝ)).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun t ht => (hd t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [fderivWithin_of_isOpen isOpen_Ioi ht, ← toSpanSingleton_deriv, (hd t ht).deriv]; simp) hr hs

/-- Liouville: the indicator of a set that satisfies an elliptic equation is constant. -/
theorem no_elliptic_set {a : V} (ha : ∀ j, 0 < a j) {U : Set V} (hU : IsOpen U)
    {p q : V} (hp : p ∈ U) (hq : q ∈ interior Uᶜ)
    (h : ∀ φ, Test φ → ∫ z in U, El a φ z = 0) : False := by
  let f : V → ℝ := U.indicator 1
  have hfm : Measurable f := measurable_one.indicator hU.measurableSet
  have hf1 : ∀ z, |f z| ≤ 1 := by
    intro z; by_cases hz : z ∈ U <;> simp [f, hz]
  have hf : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1:ℝ)).mono hfm.aestronglyMeasurable
      (Eventually.of_forall fun z => by simpa using hf1 z)
  have hfE : ∀ φ, Test φ → ∫ z, f z * El a φ z = 0 := by
    intro φ hφ
    rw [← h φ hφ, ← integral_indicator hU.measurableSet]
    congr 1; ext z
    by_cases hz : z ∈ U <;> simp [f, hz]
  obtain ⟨C, B, hC, hB, hbd⟩ := compact_bound (eta_test ha).smooth.continuous (eta_test ha).cpt
  have near (x : V) (S : Set V) (hS : S ∈ 𝓝 x) :
      ∃ r : ℝ, 0 < r ∧ ∀ y, eta a y ≠ 0 → x + r • y ∈ S := by
    obtain ⟨e, he, hes⟩ := Metric.mem_nhds_iff.mp hS
    refine ⟨e/(B+1), by positivity, fun y hy => hes ?_⟩
    have : ‖y‖ ≤ B := not_lt.mp fun h => hy ((hbd y).2 h)
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hWp : ∀ s, 0 < s → W a f p s = Z a := by
    intro s hs
    obtain ⟨r, hr, hy⟩ := near p U (hU.mem_nhds hp)
    rw [W_const ha hf hfE p hs hr, W_eq a f p hr, Z]
    congr 1; ext y
    by_cases h0 : eta a y = 0
    · simp [h0]
    · simp [f, hy y h0]
  have hWq : ∀ s, 0 < s → W a f q s = 0 := by
    intro s hs
    obtain ⟨r, hr, hy⟩ := near q Uᶜ (mem_interior_iff_mem_nhds.mp hq)
    rw [W_const ha hf hfE q hs hr, W_eq a f q hr]
    rw [← integral_zero V ℝ (μ := volume)]
    congr 1; ext y
    by_cases h0 : eta a y = 0
    · simp [h0]
    · have : q + r • y ∉ U := hy y h0
      simp [f, this]
  let v := q - p
  let F : ℕ → V → ℝ := fun n y => |eta a y - eta a (y - ((n:ℝ)+1)⁻¹ • v)|
  have hlim : Tendsto (fun n => ∫ y, F n y) atTop (𝓝 0) := by
    have ec := (eta_test ha).smooth.continuous
    have := tendsto_integral_of_dominated_convergence (μ := (volume : Measure V)) (F := F)
      (f := fun _ => (0:ℝ))
      ((Metric.closedBall (0:V) (B+‖v‖)).indicator fun _ => 2*C)
      (fun n => by
        apply Continuous.aestronglyMeasurable
        exact (ec.sub (ec.comp (continuous_id.sub continuous_const))).abs)
      ((integrable_indicator_iff (isCompact_closedBall _ _).measurableSet).mpr
        (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne))
      (fun n => Eventually.of_forall fun y => by
        have hn : ‖((n:ℝ)+1)⁻¹ • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have : ((n:ℝ)+1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [n.cast_nonneg (α := ℝ)])
          nlinarith [norm_nonneg v]
        by_cases hy : y ∈ Metric.closedBall (0:V) (B+‖v‖)
        · rw [indicator_of_mem hy, Real.norm_eq_abs, abs_abs]
          have h1 := (hbd y).1
          have h2 := (hbd (y - ((n:ℝ)+1)⁻¹ • v)).1
          exact (abs_sub _ _).trans (by linarith)
        · rw [indicator_of_notMem hy]
          rw [mem_closedBall_zero_iff, not_le] at hy
          have h1 := (hbd y).2 (by linarith [norm_nonneg v])
          have h2 := (hbd (y - ((n:ℝ)+1)⁻¹ • v)).2 (by
            have := norm_sub_norm_le y (((n:ℝ)+1)⁻¹ • v); linarith)
          simp [F, h1, h2])
      (Eventually.of_forall fun y => by
        have h1 : Tendsto (fun n : ℕ => ((n:ℝ)+1)⁻¹) atTop (𝓝 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h2 : Tendsto (fun n : ℕ => y - ((n:ℝ)+1)⁻¹ • v) atTop (𝓝 y) := by
          simpa using tendsto_const_nhds.sub (h1.smul_const v)
        have h3 := ((tendsto_const_nhds (x := eta a y)).sub ((ec.tendsto y).comp h2)).abs
        simpa [F] using h3)
    simpa using this
  have hle : ∀ n : ℕ, Z a ≤ ∫ y, F n y := by
    intro n
    have hr : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h1 := W_eq a f p hr
    have h2 := W_eq a f q hr
    rw [hWp _ hr] at h1
    rw [hWq _ hr] at h2
    have ei := (eta_test ha).integrable
    have h3 : ∫ y, f (q + ((n:ℝ)+1) • y) * eta a y =
        ∫ y, f (p + ((n:ℝ)+1) • y) * eta a (y - ((n:ℝ)+1)⁻¹ • v) := by
      rw [← integral_sub_right_eq_self _ (((n:ℝ)+1)⁻¹ • v)]
      congr 1; ext y
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
      congr 2
      simp only [v]; abel
    rw [h3] at h2
    have hm : AEStronglyMeasurable (fun y => f (p + ((n:ℝ)+1) • y)) volume :=
      (hfm.comp (measurable_const.add (measurable_id.const_smul ((n:ℝ)+1)))).aestronglyMeasurable
    have ei2 := ei.comp_sub_right (((n:ℝ)+1)⁻¹ • v)
    have hb : ∀ᵐ y : V, ‖f (p + ((n:ℝ)+1) • y)‖ ≤ 1 := Eventually.of_forall fun y => hf1 _
    have i1 := ei.bdd_mul hm hb
    have i2 := ei2.bdd_mul hm hb
    have h4 : Z a = ∫ y, f (p + ((n:ℝ)+1) • y) * (eta a y - eta a (y - ((n:ℝ)+1)⁻¹ • v)) := by
      simp only [mul_sub]
      rw [integral_sub i1 i2, ← h1, ← h2, sub_zero]
    rw [h4]
    apply integral_mono ((i1.sub i2).congr (Eventually.of_forall fun y => by
      simp only [Pi.sub_apply]; ring)) (ei.sub ei2).abs
    intro y
    calc f (p + ((n:ℝ)+1) • y) * (eta a y - eta a (y - ((n:ℝ)+1)⁻¹ • v))
        ≤ |f (p + ((n:ℝ)+1) • y) * (eta a y - eta a (y - ((n:ℝ)+1)⁻¹ • v))| := le_abs_self _
      _ ≤ 1 * |eta a y - eta a (y - ((n:ℝ)+1)⁻¹ • v)| := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf1 _) (abs_nonneg _)
      _ = _ := one_mul _
  exact absurd (ge_of_tendsto hlim (Eventually.of_forall hle)) (not_le.mpr (Z_pos ha))

end OpenRange
