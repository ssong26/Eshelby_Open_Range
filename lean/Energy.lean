import Theta
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Positivity of the energy `∫ σ Tσ` for `c < 0`, by Gaussians. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff Matrix
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem Ga_t2 {z : V} (hz : z ≠ 0) : IntegrableOn (fun t => t^2*Ga t z) (Ioi 0) ∧
    ∫ t in Ioi (0:ℝ), t^2*Ga t z = Real.sqrt Real.pi/(4*(R z)^3) := by
  have hr := Pole.rpos hz
  have hr2 : 0 < (R z)^2 := by positivity
  have e : ∀ t, t^2*Ga t z = t^(2:ℝ)*Real.exp (-(R z)^2*t^(2:ℝ)) := fun t => by
    rw [Real.rpow_two]; unfold Ga; rw [sq_eq]; congr 2; ring
  simp only [e]
  constructor
  · have := integrableOn_rpow_mul_exp_neg_mul_sq hr2 (show (-1:ℝ) < 2 by norm_num)
    simpa only [Real.rpow_two] using this
  · rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) hr2]
    have h1 : Real.Gamma ((2+1)/2) = Real.sqrt Real.pi/2 := by
      rw [show ((2:ℝ)+1)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    have h2 : ((R z)^2)^(-((2:ℝ)+1)/2) = ((R z)^3)⁻¹ := by
      rw [← Real.rpow_natCast (R z) 2, ← Real.rpow_mul hr.le, ← Real.rpow_natCast (R z) 3, ← Real.rpow_neg hr.le]
      norm_num
    rw [h1, h2]; field_simp; norm_num

/-- the integrand -/
def qg (δ t : ℝ) (z : V) : ℝ := (1 + δ*(1 - 2*t^2*(z 2)^2))*Ga t z

theorem qg_cont (δ : ℝ) : Continuous (Function.uncurry fun (z : V) (t : ℝ) => qg δ t z) := by
  unfold Function.uncurry qg Ga
  have := sq_smooth.continuous
  fun_prop

theorem kernel_gauss {c : ℝ} (hc : c < 0) {z : V} (hz : z ≠ 0) :
    IntegrableOn (fun t => qg (-1/(2*c)) t z) (Ioi 0) ∧
    Pole.k c z / c = 1/(2*Real.pi*Real.sqrt Real.pi) * ∫ t in Ioi (0:ℝ), qg (-1/(2*c)) t z := by
  have hr := Pole.rpos hz
  obtain ⟨i1, v1⟩ := Ga_Ioi hz
  obtain ⟨i2, v2⟩ := Ga_t2 hz
  let δ := -1/(2*c)
  have e : ∀ t, qg δ t z = (1+δ)*Ga t z - (2*δ*(z 2)^2)*(t^2*Ga t z) := fun t => by unfold qg; ring
  change IntegrableOn (fun t => qg δ t z) (Ioi 0) ∧ _ = _ * ∫ t in Ioi (0:ℝ), qg δ t z
  simp only [e]
  refine ⟨(i1.const_mul _).sub (i2.const_mul _), ?_⟩
  rw [integral_sub (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, v1, v2]
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hp := Real.pi_pos
  have hc' := hc.ne
  unfold Pole.k Pole.h2 Pole.n
  simp only [δ]
  field_simp
  ring

/-- the absolute integrand is controlled by `1/|z|` -/
theorem qg_abs {δ : ℝ} (hδ : 0 ≤ δ) {z : V} (hz : z ≠ 0) : ∫ t in Ioi (0:ℝ), ‖qg δ t z‖ ≤
    (1+2*δ)*Real.sqrt Real.pi * (1/R z) := by
  have hr := Pole.rpos hz
  obtain ⟨i1, v1⟩ := Ga_Ioi hz
  obtain ⟨i2, v2⟩ := Ga_t2 hz
  have h2 : (z 2)^2 ≤ (R z)^2 := by rw [← sq_abs (z 2)]; gcongr; exact coord_le_R z 2
  have hs : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc ∫ t in Ioi (0:ℝ), ‖qg δ t z‖ ≤ ∫ t in Ioi (0:ℝ), ((1+δ)*Ga t z + (2*δ*(z 2)^2)*(t^2*Ga t z)) := by
        apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
          ((i1.const_mul _).add (i2.const_mul _))
        refine Eventually.of_forall fun t => ?_
        have g := Ga_pos t z
        change ‖qg δ t z‖ ≤ (1+δ)*Ga t z + (2*δ*(z 2)^2)*(t^2*Ga t z)
        have a : 0 ≤ (2*δ*(z 2)^2)*(t^2*Ga t z) := by positivity
        have b : 0 ≤ (1+δ)*Ga t z := by positivity
        rw [Real.norm_eq_abs, show qg δ t z = (1+δ)*Ga t z - (2*δ*(z 2)^2)*(t^2*Ga t z) by unfold qg; ring, abs_le]
        constructor <;> linarith
    _ = (1+δ)*(Real.sqrt Real.pi/(2*R z)) + (2*δ*(z 2)^2)*(Real.sqrt Real.pi/(4*(R z)^3)) := by
        rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, v1, v2]
    _ ≤ (1+δ)*(Real.sqrt Real.pi/(2*R z)) + (2*δ*(R z)^2)*(Real.sqrt Real.pi/(4*(R z)^3)) := by gcongr
    _ = (1/2+δ)*Real.sqrt Real.pi*(1/R z) := by field_simp; ring
    _ ≤ _ := by
        have h3 : 1/2+δ ≤ 1+2*δ := by linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h3 hs.le) (by positivity)

/-! ### squares -/
theorem density_int {σ : V → ℝ} (h : Density σ) : Integrable σ := by
  obtain ⟨C, hC⟩ := h.bound
  have hK := h.supp.isCompact
  refine Integrable.mono' (g := (tsupport σ).indicator fun _ => C)
    ((integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne))
    h.meas.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport σ
  · rw [indicator_of_mem hy]; exact hC y
  · rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy, norm_zero]

theorem square {σ : V → ℝ} (h : Density σ) {Q : V → ℝ} (hQ : Continuous Q) {C : ℝ}
    (hC : ∀ z, |Q z| ≤ C) (hi : Integrable Q) :
    (Integrable fun q : V × V => σ q.1 * σ q.2 * ∫ u, Q (q.1 - u) * Q (q.2 - u)) ∧
    (Integrable fun u => (∫ x, σ x * Q (x - u))^2) ∧
    ∫ q : V × V, σ q.1 * σ q.2 * ∫ u, Q (q.1 - u) * Q (q.2 - u) = ∫ u, (∫ x, σ x * Q (x - u))^2 := by
  have hσ := density_int h
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let F : (V × V) → V → ℝ := fun q u => σ q.1 * σ q.2 * (Q (q.1 - u) * Q (q.2 - u))
  have hm : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure (V × V)).prod volume) := by
    have h1 := h.meas
    have h2 := hQ.measurable
    have : Measurable (Function.uncurry F) := by unfold Function.uncurry; simp only [F]; fun_prop
    exact this.aestronglyMeasurable
  have hin : ∀ q : V × V, Integrable (fun u => Q (q.1 - u) * Q (q.2 - u)) := fun q =>
    (hi.comp_sub_left q.1).mul_bdd (c := C) (hQ.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun u => hC _)
  have hF : Integrable (Function.uncurry F) ((volume : Measure (V × V)).prod volume) := by
    rw [integrable_prod_iff hm]
    constructor
    · refine Eventually.of_forall fun q => ?_
      have := Integrable.const_mul (hin q) (σ q.1 * σ q.2)
      exact this
    have hg : Integrable (fun q : V × V => |σ q.1| * |σ q.2| * (C * ∫ u, |Q u|)) := by
      have := Integrable.mul_const (hσ.abs.mul_prod hσ.abs) (C * ∫ u, |Q u|)
      exact this
    refine Integrable.mono' hg hm.norm.integral_prod_right' (Eventually.of_forall fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have e : ∀ u, ‖Function.uncurry F (q, u)‖ = |σ q.1| * |σ q.2| * (|Q (q.1 - u)| * |Q (q.2 - u)|) := by
      intro u; simp only [Function.uncurry, F, norm_mul, Real.norm_eq_abs]
    simp only [e]
    rw [integral_const_mul]
    gcongr
    rw [← integral_const_mul, ← integral_sub_left_eq_self (fun u => C * |Q u|) volume q.1]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
      (((hi.comp_sub_left q.1).abs).const_mul C)
    refine Eventually.of_forall fun u => ?_
    change |Q (q.1 - u)| * |Q (q.2 - u)| ≤ C * |Q (q.1 - u)|
    rw [mul_comm C]; gcongr; exact hC _
  have e2 : ∀ u, ∫ q : V × V, F q u = (∫ x, σ x * Q (x - u))^2 := by
    intro u
    have := integral_prod_mul (μ := (volume : Measure V)) (ν := (volume : Measure V))
      (fun x => σ x * Q (x - u)) (fun x => σ x * Q (x - u))
    rw [pow_two, ← this]
    congr 1; ext q; simp only [F]; ring
  have e1 : ∀ q, ∫ u, F q u = σ q.1 * σ q.2 * ∫ u, Q (q.1 - u) * Q (q.2 - u) := fun q => integral_const_mul _ _
  refine ⟨hF.integral_prod_left.congr (Eventually.of_forall e1), hF.integral_prod_right.congr (Eventually.of_forall e2), ?_⟩
  have := integral_integral_swap hF
  simp only [e1, e2] at this
  exact this

/-! ### Gaussian convolutions -/
theorem Ga_even (t : ℝ) (z : V) : Ga t (-z) = Ga t z := by unfold Ga sq; simp

theorem coord_Ga {t : ℝ} (ht : t ≠ 0) (z : V) : |z 2 * Ga t z| ≤ 1/|t| ∧ (z 2)^2*Ga t z ≤ (2/t^2) * Ga (t/2) z := by
  have g := Ga_pos t z
  have hq : (z 2)^2 ≤ sq z := Finset.single_le_sum (f := fun j => (z j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 2)
  have ht2 : 0 < t^2 := by positivity
  have key : t^2*(z 2)^2 * Ga t z ≤ 1 := by
    have h1 := Real.add_one_le_exp (t^2*sq z)
    have h2 : Real.exp (t^2*sq z) * Ga t z = 1 := by unfold Ga; rw [← Real.exp_add]; simp
    calc t^2*(z 2)^2 * Ga t z ≤ Real.exp (t^2*sq z) * Ga t z := by gcongr; nlinarith
      _ = 1 := h2
  constructor
  · rw [le_div_iff₀ (abs_pos.mpr ht), abs_mul, abs_of_pos g]
    apply abs_le_one_iff_mul_self_le_one.mpr _ |>.trans' (le_abs_self _)
    have hl := Ga_le t z
    have : (|z 2| * Ga t z * |t|) * (|z 2| * Ga t z * |t|) = (t^2*(z 2)^2 * Ga t z) * Ga t z := by
      rw [← sq_abs t, ← sq_abs (z 2)]; ring
    rw [this]
    exact mul_le_one₀ key g.le hl
  · have h1 := Real.add_one_le_exp (3/4*(t^2*sq z))
    have h2 : Real.exp (3/4*(t^2*sq z)) * Ga t z = Ga (t/2) z := by
      unfold Ga; rw [← Real.exp_add]; congr 1; ring
    rw [div_mul_eq_mul_div, le_div_iff₀ ht2]
    have h3 : t^2*(z 2)^2 ≤ t^2*sq z := by gcongr
    have h4 : 0 ≤ t^2*(z 2)^2 := by positivity
    calc (z 2)^2*Ga t z*t^2 = (t^2*(z 2)^2)*Ga t z := by ring
      _ ≤ (2*Real.exp (3/4*(t^2*sq z)))*Ga t z := by
          have := Real.exp_pos (3/4*(t^2*sq z))
          exact mul_le_mul_of_nonneg_right (by linarith) g.le
      _ = 2*Ga (t/2) z := by rw [mul_assoc, h2]

theorem coord2_int {t : ℝ} (ht : t ≠ 0) : Integrable (fun z : V => (z 2)^2*Ga t z) ∧
    ∫ z, (z 2)^2*Ga t z = (∫ z, Ga t z)/(2*t^2) := by
  have hc := (Ga_smooth t).continuous
  have i0 := (Ga_int ht).1
  have i2 : Integrable (fun z : V => (z 2)^2*Ga t z) := by
    refine Integrable.mono' (((Ga_int (t := t/2) (by positivity)).1).const_mul (2/t^2))
      (by fun_prop : Continuous fun z : V => (z 2)^2*Ga t z).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (Ga_pos t z).le)]
    exact (coord_Ga ht z).2
  have i1 : Integrable (fun z : V => z 2*Ga t z) := by
    refine Integrable.mono' (i0.add i2)
      (by fun_prop : Continuous fun z : V => z 2*Ga t z).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have g := Ga_pos t z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos g]
    change _ ≤ Ga t z + (z 2)^2*Ga t z
    have : |z 2| ≤ 1 + (z 2)^2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|z 2| - 1/2)]
    calc _ ≤ (1 + (z 2)^2)*Ga t z := by gcongr
      _ = _ := by ring
  refine ⟨i2, ?_⟩
  have hd := pd_smooth (Ga_smooth t) 2
  have hd2 := pd_smooth hd 2
  have j1 : Integrable (pd 2 (Ga t)) := (i1.const_mul (-2*t^2)).congr (Eventually.of_forall fun z => by
    simp only [pd_Ga]; ring)
  have j2 : Integrable (pd 2 (pd 2 (Ga t))) := ((i2.const_mul (4*t^4)).sub (i0.const_mul (2*t^2))).congr
    (Eventually.of_forall fun z => by simp only [pd2_Ga, Pi.sub_apply]; ring)
  have := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
    (f := fun _ => (1:ℝ)) (g := pd 2 (Ga t)) (v := Pi.single 2 1)
    (by simp) (by simp only [one_mul]; exact j2) (by simpa using j1)
    (fun _ _ => differentiableAt_const _) (fun x _ => hd.differentiable (by simp) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, ContinuousLinearMap.zero_apply, zero_mul,
    integral_zero, neg_zero] at this
  have h0 : ∫ z, pd 2 (pd 2 (Ga t)) z = 0 := this
  have e : ∀ z, pd 2 (pd 2 (Ga t)) z = 4*t^4*((z 2)^2*Ga t z) - 2*t^2*Ga t z := fun z => by rw [pd2_Ga]; ring
  simp only [e] at h0
  rw [integral_sub (i2.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul] at h0
  field_simp
  have ht2 : 0 < t^2 := by positivity
  nlinarith

/-- `g = exp(-2t²|z|²)` -/
def g1 (t : ℝ) (z : V) : ℝ := Ga t z * Ga t z
def g2 (t : ℝ) (z : V) : ℝ := z 2 * g1 t z

theorem g1_eq (t : ℝ) (z : V) : g1 t z = Real.exp (-(2*t^2*sq z)) := by
  unfold g1 Ga; rw [← Real.exp_add]; congr 1; ring

theorem g1_even (t : ℝ) (x u : V) : g1 t (x - u) = g1 t (u - x) := by
  unfold g1; rw [← neg_sub u x, Ga_even]

theorem prod_id (t : ℝ) (x y u : V) :
    g1 t (x - u) * g1 t (y - u) = Ga t (x - y) * Ga (2*t) (u - (1/2:ℝ) • (x + y)) := by
  rw [g1_eq, g1_eq]; unfold Ga; rw [← Real.exp_add, ← Real.exp_add]; congr 1
  unfold sq; simp only [Fin.sum_univ_three, Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem conv1 (t : ℝ) (x y : V) : ∫ u, g1 t (x - u) * g1 t (y - u) = Ga t (x - y) * ∫ v, Ga (2*t) v := by
  simp only [prod_id]
  rw [integral_const_mul, integral_sub_right_eq_self (fun u => Ga (2*t) u)]

theorem conv2 {t : ℝ} (ht : t ≠ 0) (x y : V) : ∫ u, g2 t (x - u) * g2 t (y - u) =
    (1 - 2*t^2*((x-y) 2)^2) * Ga t (x - y) * ((∫ v, Ga (2*t) v)/(8*t^2)) := by
  have h2t : 2*t ≠ 0 := by positivity
  obtain ⟨i2, v2⟩ := coord2_int h2t
  have i0 := (Ga_int h2t).1
  have e : ∀ u, g2 t (x - u) * g2 t (y - u) = Ga t (x - y) *
      (fun v : V => (v 2)^2*Ga (2*t) v - ((x-y) 2)^2/4*Ga (2*t) v) (u - (1/2:ℝ) • (x + y)) := by
    intro u
    have := prod_id t x y u
    unfold g2
    calc _ = (x-u) 2 * (y-u) 2 * (g1 t (x - u) * g1 t (y - u)) := by ring
      _ = _ := by
        rw [this]; simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring
  simp only [e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun v : V => (v 2)^2*Ga (2*t) v - ((x-y) 2)^2/4*Ga (2*t) v),
    integral_sub i2 (i0.const_mul _), integral_const_mul, v2]
  field_simp; ring

/-! ### Fubini in `t` -/
theorem pair_int {σ : V → ℝ} (h : Density σ) {k : V → ℝ} (hk : LocallyIntegrable k volume) :
    Integrable (fun q : V × V => σ q.1 * σ q.2 * k (q.1 - q.2)) ∧
    ∫ q : V × V, σ q.1 * σ q.2 * k (q.1 - q.2) = ∫ x, σ x * conv σ k x := by
  have hm : AEStronglyMeasurable (fun q : V × V => σ q.1 * σ q.2 * k (q.1 - q.2)) ((volume : Measure V).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : V × V => k (p.1 - p.2)) ((volume : Measure V).prod volume) :=
      hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact ((h.meas.comp measurable_fst).mul (h.meas.comp measurable_snd)).aestronglyMeasurable.mul h1
  have hi : Integrable (fun q : V × V => σ q.1 * σ q.2 * k (q.1 - q.2)) ((volume : Measure V).prod volume) := by
    rw [integrable_prod_iff hm]
    constructor
    · refine Eventually.of_forall fun x => ((Pole.absolute h hk x).const_mul (σ x)).congr
        (Eventually.of_forall fun y => ?_)
      simp only; ring
    · have e' : (fun x => ∫ y, ‖σ x * σ y * k (x - y)‖) = fun x => ‖σ x‖ * ∫ y, ‖k (x - y) * σ y‖ := by
        ext x
        rw [← integral_const_mul]
        congr 1; ext y; simp only [norm_mul, Real.norm_eq_abs]; ring
      change Integrable (fun x => ∫ y, ‖σ x * σ y * k (x - y)‖) volume
      rw [e']
      have hc := Pole.convNorm h hk
      obtain ⟨M, hM⟩ := h.supp.isCompact.exists_bound_of_continuousOn hc.continuousOn
      refine Integrable.mono' ((density_int h).norm.mul_const M)
        (h.meas.norm.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      rw [norm_mul, norm_norm]
      by_cases hx : x ∈ tsupport σ
      · exact mul_le_mul_of_nonneg_left (hM x hx) (norm_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx]
  refine ⟨hi, ?_⟩
  have := integral_prod _ hi
  refine this.trans ?_
  congr 1; ext x
  unfold Pole.conv
  rw [← integral_const_mul]; congr 1; ext y; simp only; ring

theorem offdiag : ∀ᵐ q : V × V, q.1 - q.2 ≠ 0 := by
  have := (quasiMeasurePreserving_sub_of_right_invariant (volume : Measure V) (volume : Measure V)).ae
    ((volume : Measure V).ae_ne 0)
  exact this

/-- the slice at Gaussian parameter `t` -/
def EE (δ : ℝ) (σ : V → ℝ) (t : ℝ) : ℝ := ∫ q : V × V, σ q.1 * σ q.2 * qg δ t (q.1 - q.2)

theorem energy_formula {σ : V → ℝ} (h : Density σ) {c : ℝ} (hc : c < 0) :
    IntegrableOn (EE (-1/(2*c)) σ) (Ioi 0) ∧
    ∫ x, σ x * TT c σ x = 1/(2*Real.pi*Real.sqrt Real.pi) * ∫ t in Ioi (0:ℝ), EE (-1/(2*c)) σ t := by
  let δ := -1/(2*c)
  have hδ : 0 ≤ δ := by
    have : δ = 1/(2*(-c)) := by simp only [δ]; field_simp
    rw [this]; have : 0 < -c := by linarith
    positivity
  let F : (V × V) → ℝ → ℝ := fun q t => σ q.1 * σ q.2 * qg δ t (q.1 - q.2)
  have hm : AEStronglyMeasurable (Function.uncurry F) ((volume : Measure (V × V)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    have h1 := h.meas
    have h2 := (qg_cont δ).measurable
    have h3 : Measurable (fun p : (V × V) × ℝ => qg δ p.2 (p.1.1 - p.1.2)) := by
      have m : Measurable fun p : (V × V) × ℝ => ((p.1.1 - p.1.2, p.2) : V × ℝ) := by fun_prop
      have := h2.comp m
      simpa only [Function.uncurry, Function.comp_def] using this
    have : Measurable (Function.uncurry F) :=
      ((h1.comp measurable_fst.fst).mul (h1.comp measurable_fst.snd)).mul h3
    exact this.aestronglyMeasurable
  have ha : ∀ᵐ q : V × V, Integrable (fun t => Function.uncurry F (q, t)) (volume.restrict (Ioi (0:ℝ))) := by
    filter_upwards [offdiag] with q hq
    have := Integrable.const_mul (kernel_gauss hc hq).1 (σ q.1 * σ q.2)
    exact this
  have hF : Integrable (Function.uncurry F) ((volume : Measure (V × V)).prod (volume.restrict (Ioi (0:ℝ)))) := by
    refine (integrable_prod_iff hm).mpr ⟨ha, ?_⟩
    · have hg := Integrable.const_mul ((pair_int h invR_LI).1.norm) ((1+2*δ)*Real.sqrt Real.pi)
      refine Integrable.mono' hg
        hm.norm.integral_prod_right' ?_
      filter_upwards [offdiag] with q hq
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
      have e : ∀ t, ‖Function.uncurry F (q, t)‖ = ‖σ q.1 * σ q.2‖ * ‖qg δ t (q.1 - q.2)‖ := fun t => norm_mul _ _
      simp only [e]
      rw [integral_const_mul, norm_mul (σ q.1 * σ q.2), Real.norm_eq_abs (1/R (q.1 - q.2)),
        abs_of_pos (by have := Pole.rpos hq; positivity : 0 < 1/R (q.1-q.2))]
      calc _ ≤ ‖σ q.1 * σ q.2‖ * ((1+2*δ)*Real.sqrt Real.pi*(1/R (q.1-q.2))) := by
            gcongr; exact qg_abs hδ hq
        _ = _ := by ring
  have hsw := integral_integral_swap hF
  refine ⟨hF.integral_prod_right, ?_⟩
  change _ = _ * ∫ t in Ioi (0:ℝ), ∫ q, F q t
  rw [← hsw]
  have hk := (pair_int h (Pole.kLI c)).2
  have e1 : ∀ x, σ x * TT c σ x = c⁻¹ * (σ x * conv σ (Pole.k c) x) := fun x => by unfold TT; ring
  simp only [e1]
  rw [integral_const_mul, ← hk, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [offdiag] with q hq
  have := (kernel_gauss hc hq).2
  have e2 : ∫ t in Ioi (0:ℝ), F q t = σ q.1 * σ q.2 * ∫ t in Ioi (0:ℝ), qg δ t (q.1 - q.2) := integral_const_mul _ _
  rw [e2]
  calc _ = σ q.1 * σ q.2 * (Pole.k c (q.1 - q.2) / c) := by ring
    _ = _ := by rw [this]; ring

theorem EE_eq {σ : V → ℝ} (h : Density σ) (δ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    EE δ σ t * (∫ v, Ga (2*t) v) = (∫ u, (∫ x, σ x * g1 t (x - u))^2) +
      8*δ*t^2 * ∫ u, (∫ x, σ x * g2 t (x - u))^2 := by
  have hc := (Ga_smooth t).continuous
  have c1 : Continuous (g1 t) := hc.mul hc
  have c2 : Continuous (g2 t) := by unfold g2; fun_prop
  have b1 : ∀ z, |g1 t z| ≤ 1 := fun z => by
    have a := Ga_pos t z; have b := Ga_le t z
    unfold g1; rw [abs_of_pos (by positivity)]; nlinarith
  have b2 : ∀ z, |g2 t z| ≤ 1/|t| := fun z => by
    have a := Ga_pos t z; have b := Ga_le t z
    have := (coord_Ga ht z).1
    unfold g2 g1; rw [← mul_assoc, abs_mul, abs_of_pos a]
    calc _ ≤ |z 2 * Ga t z| * 1 := by gcongr
      _ ≤ _ := by rw [mul_one]; exact this
  have i1 : Integrable (g1 t) := by
    refine Integrable.mono' (Ga_int ht).1 c1.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have a := Ga_pos t z; have b := Ga_le t z
    unfold g1; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith
  have i2 : Integrable (g2 t) := by
    refine Integrable.mono' ((Ga_int ht).1.mul_const (1/|t|)) c2.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have a := Ga_pos t z
    have := (coord_Ga ht z).1
    unfold g2 g1; rw [← mul_assoc, Real.norm_eq_abs, abs_mul, abs_of_pos a, mul_comm]
    gcongr
  obtain ⟨s1, _, s2⟩ := square h c1 b1 i1
  obtain ⟨s3, _, s4⟩ := square h c2 b2 i2
  have q := integral_add s1 (s3.const_mul (8*δ*t^2))
  rw [integral_const_mul] at q
  rw [← s2, ← s4, ← q]
  unfold EE
  rw [← integral_mul_const]
  congr 1; ext q
  rw [conv1, conv2 ht]
  unfold qg
  field_simp

theorem EE_ge {σ : V → ℝ} (h : Density σ) {δ : ℝ} (hδ : 0 ≤ δ) {t : ℝ} (ht : t ≠ 0) :
    0 ≤ EE δ σ t ∧ (EE δ σ t = 0 → ∀ u, ∫ x, σ x * g1 t (x - u) = 0) := by
  have hI : 0 < ∫ v, Ga (2*t) v := by
    rw [(Ga_int (by positivity)).2]; have := Real.pi_pos; positivity
  have h1 : 0 ≤ ∫ u, (∫ x, σ x * g1 t (x - u))^2 := integral_nonneg fun _ => sq_nonneg _
  have h2 : 0 ≤ ∫ u, (∫ x, σ x * g2 t (x - u))^2 := integral_nonneg fun _ => sq_nonneg _
  have h3 := EE_eq h δ ht
  have h4 : 0 ≤ 8*δ*t^2 * ∫ u, (∫ x, σ x * g2 t (x - u))^2 := by positivity
  constructor
  · by_contra hcon
    have := mul_neg_of_neg_of_pos (not_le.mp hcon) hI
    linarith
  · intro h0
    rw [h0, zero_mul] at h3
    have h5 : ∫ u, (∫ x, σ x * g1 t (x - u))^2 = 0 := by linarith
    have hc := (Ga_smooth t).continuous
    have c1 : Continuous (g1 t) := hc.mul hc
    have b1 : ∀ z, |g1 t z| ≤ 1 := fun z => by
      have a := Ga_pos t z; have b := Ga_le t z
      unfold g1; rw [abs_of_pos (by positivity)]; nlinarith
    have i1 : Integrable (g1 t) := by
      refine Integrable.mono' (Ga_int ht).1 c1.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      have a := Ga_pos t z; have b := Ga_le t z
      unfold g1; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith
    have hS : Continuous fun u => ∫ x, σ x * g1 t (x - u) := by
      have : (fun u => ∫ x, σ x * g1 t (x - u)) = conv σ (g1 t) := by
        ext u; unfold Pole.conv; congr 1; ext x
        rw [g1_even t x u, mul_comm]
      rw [this]; exact Pole.contConv h i1.locallyIntegrable
    have h6 := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (square h c1 b1 i1).2.1).mp h5
    have h7 := Continuous.ae_eq_iff_eq volume (hS.pow 2) continuous_zero |>.mp h6
    intro u
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (congrFun h7 u)

/-- **Positivity**, eq. (pos) of the paper. -/
theorem energy_pos {σ : V → ℝ} (h : Density σ) {c : ℝ} (hc : c < 0) :
    0 ≤ ∫ x, σ x * TT c σ x ∧ (∫ x, σ x * TT c σ x = 0 → σ =ᵐ[volume] 0) := by
  have hδ : 0 ≤ -1/(2*c) := by
    have : -1/(2*c) = 1/(2*(-c)) := by field_simp
    rw [this]; have : 0 < -c := by linarith
    positivity
  obtain ⟨hi, he⟩ := energy_formula h hc
  set δ := -1/(2*c)
  have hp := Real.pi_pos
  have hC : 0 < 1/(2*Real.pi*Real.sqrt Real.pi) := by have := Real.sqrt_pos.mpr hp; positivity
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] EE (-1/(2*c)) σ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (EE_ge h hδ (ne_of_gt ht)).1
  refine ⟨by rw [he]; exact mul_nonneg hC.le (integral_nonneg_of_ae hnn), fun h0 => ?_⟩
  rw [he] at h0
  have h1 := (mul_eq_zero.mp h0).resolve_left hC.ne'
  have h2 := (integral_eq_zero_iff_of_nonneg_ae hnn hi).mp h1
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioi] at h2
  -- good parameters tending to infinity
  have hex : ∀ n : ℕ, ∃ t : ℝ, (n:ℝ) + 1 ≤ t ∧ ∀ u, ∫ x, σ x * g1 t (x - u) = 0 := by
    intro n
    by_contra hcon
    push Not at hcon
    have h3 : Ioi ((n:ℝ)+1) ⊆ {t | ¬(t ∈ Ioi (0:ℝ) → EE (-1/(2*c)) σ t = (0 : ℝ → ℝ) t)} := by
      intro t ht hh
      have ht' : (n:ℝ)+1 < t := ht
      have ht0 : 0 < t := by linarith [n.cast_nonneg (α := ℝ)]
      obtain ⟨u, hu⟩ := hcon t ht'.le
      exact hu ((EE_ge h hδ ht0.ne').2 (hh ht0) u)
    have h4 := measure_mono_null h3 (ae_iff.mp h2)
    simp at h4
  choose T hT1 hT2 using hex
  have hT0 : ∀ n, 0 < T n := fun n => lt_of_lt_of_le (by positivity) (hT1 n)
  have hTinf : Tendsto T atTop atTop := tendsto_atTop_mono (fun n => (by linarith [hT1 n] : (n:ℝ) ≤ T n)) tendsto_natCast_atTop_atTop
  have hσ := density_int h
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hσ.locallyIntegrable fun φ hφ1 hφ2 => ?_
  have hφ : Test φ := ⟨hφ1, hφ2⟩
  have hφc := hφ1.continuous
  obtain ⟨C, _, hC', _, hbd⟩ := compact_bound hφc hφ2
  have c1 : ∀ t, Continuous (g1 t) := fun t => (Ga_smooth t).continuous.mul (Ga_smooth t).continuous
  have i1 : Integrable (g1 1) := by
    refine Integrable.mono' (Ga_int one_ne_zero).1 (c1 1).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have a := Ga_pos 1 z; have b := Ga_le 1 z
    unfold g1; rw [Real.norm_eq_abs, abs_of_pos (by positivity)]; nlinarith
  have hgp : ∀ z, 0 < g1 1 z := fun z => mul_pos (Ga_pos 1 z) (Ga_pos 1 z)
  have hJ : 0 < ∫ z, g1 1 z := by
    rw [integral_pos_iff_support_of_nonneg (fun z => (hgp z).le) i1]
    have : Function.support (g1 1) = univ := by
      ext z; simp only [Function.mem_support, mem_univ, iff_true]; exact (mul_pos (Ga_pos 1 z) (Ga_pos 1 z)).ne'
    rw [this]; simp
  -- mollified test function
  have hzero : ∀ n, ∫ x, σ x * ∫ y, g1 1 y * φ (x + (T n)⁻¹ • y) = 0 := by
    intro n
    have ht := hT0 n
    have hb1 : ∀ z, |g1 (T n) z| ≤ 1 := fun z => by
      have a := Ga_pos (T n) z; have b := Ga_le (T n) z
      unfold g1; rw [abs_of_pos (by positivity)]; nlinarith
    have hint : Integrable (Function.uncurry fun x u : V => σ x * g1 (T n) (x - u) * φ u) ((volume : Measure V).prod volume) := by
      refine Integrable.mono' (hσ.abs.mul_prod hφ.integrable.abs) ?_ (Eventually.of_forall fun q => ?_)
      · have a1 := h.meas; have a2 := (c1 (T n)).measurable; have a3 := hφc.measurable
        have : Measurable (Function.uncurry fun x u : V => σ x * g1 (T n) (x - u) * φ u) := by
          unfold Function.uncurry; fun_prop
        exact this.aestronglyMeasurable
      · simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
        calc _ ≤ |σ q.1| * 1 * |φ q.2| := by gcongr; exact hb1 _
          _ = _ := by ring
    have hsw := integral_integral_swap hint
    have e1 : ∀ u, ∫ x, σ x * g1 (T n) (x - u) * φ u = 0 := fun u => by
      rw [integral_mul_const, hT2, zero_mul]
    simp only [e1, integral_zero] at hsw
    have e2 : ∀ x, ∫ u, σ x * g1 (T n) (x - u) * φ u = ((T n)^3)⁻¹ * (σ x * ∫ y, g1 1 y * φ (x + (T n)⁻¹ • y)) := by
      intro x
      have hc := Measure.integral_comp_smul_of_nonneg (volume : Measure V)
        (fun y => g1 1 y * φ (x + (T n)⁻¹ • y)) (T n) (hR := ht.le)
      have hf : Module.finrank ℝ V = 3 := by simp [V, JohnV4.V, LeanSolid.Math.Vector]
      rw [hf, smul_eq_mul] at hc
      have e4 : ∀ z : V, g1 1 (T n • z) * φ (x + (T n)⁻¹ • T n • z) = g1 (T n) z * φ (x + z) := by
        intro z
        rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul, g1_eq, g1_eq]
        congr 3
        unfold sq
        simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring
      simp only [e4] at hc
      have e5 : ∫ u, σ x * g1 (T n) (x - u) * φ u = σ x * ∫ z, g1 (T n) z * φ (x + z) := by
        rw [← integral_const_mul, ← integral_add_right_eq_self _ x]
        congr 1; ext z
        have : g1 (T n) (x - (z + x)) = g1 (T n) z := by
          unfold g1; rw [show x - (z + x) = -z by abel, Ga_even]
        rw [this, add_comm z x]; ring
      rw [e5, hc]; ring
    simp only [e2] at hsw
    rw [integral_const_mul] at hsw
    exact (mul_eq_zero.mp hsw).resolve_left (by positivity)
  have hin : ∀ x, Tendsto (fun n => ∫ y, g1 1 y * φ (x + (T n)⁻¹ • y)) atTop (𝓝 ((∫ y, g1 1 y) * φ x)) := by
    intro x
    rw [← integral_mul_const]
    apply tendsto_integral_of_dominated_convergence (fun y => g1 1 y * C)
    · exact fun n => ((c1 1).mul (hφc.comp (by fun_prop))).aestronglyMeasurable
    · exact i1.mul_const C
    · intro n
      refine Eventually.of_forall fun y => ?_
      have := mul_pos (Ga_pos 1 y) (Ga_pos 1 y)
      rw [Real.norm_eq_abs, abs_mul]
      change |g1 1 y| * _ ≤ _
      rw [abs_of_pos (show 0 < g1 1 y from this)]
      exact mul_le_mul_of_nonneg_left (hbd _).1 this.le
    · refine Eventually.of_forall fun y => Tendsto.const_mul _ ?_
      have h1 : Tendsto (fun n => x + (T n)⁻¹ • y) atTop (𝓝 x) := by
        have := (tendsto_inv_atTop_zero.comp hTinf).smul_const y
        rw [zero_smul] at this
        simpa using this.const_add x
      exact (hφc.tendsto x).comp h1
  have hout : Tendsto (fun n => ∫ x, σ x * ∫ y, g1 1 y * φ (x + (T n)⁻¹ • y)) atTop
      (𝓝 (∫ x, σ x * ((∫ y, g1 1 y) * φ x))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => |σ x| * ((∫ y, g1 1 y) * C))
    · intro n
      refine h.meas.aestronglyMeasurable.mul ?_
      have : Continuous (Function.uncurry fun (x y : V) => g1 1 y * φ (x + (T n)⁻¹ • y)) := by
        unfold Function.uncurry; have := c1 1; fun_prop
      exact (this.aestronglyMeasurable (μ := (volume : Measure V).prod volume)).integral_prod_right'
    · exact hσ.abs.mul_const _
    · intro n
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul]
      gcongr
      rw [← integral_mul_const, ← Real.norm_eq_abs]
      apply norm_integral_le_of_norm_le (i1.mul_const C)
      refine Eventually.of_forall fun y => ?_
      have := mul_pos (Ga_pos 1 y) (Ga_pos 1 y)
      rw [Real.norm_eq_abs, abs_mul]
      change |g1 1 y| * _ ≤ _
      rw [abs_of_pos (show 0 < g1 1 y from this)]
      exact mul_le_mul_of_nonneg_left (hbd _).1 this.le
    · exact Eventually.of_forall fun x => (hin x).const_mul _
  simp only [hzero] at hout
  have h9 := tendsto_nhds_unique hout tendsto_const_nhds
  have e : ∀ x, σ x * ((∫ y, g1 1 y) * φ x) = (∫ y, g1 1 y) * (φ x • σ x) := fun x => by rw [smul_eq_mul]; ring
  simp only [e] at h9
  rw [integral_const_mul] at h9
  exact (mul_eq_zero.mp h9).resolve_left hJ.ne'

end OpenRange
