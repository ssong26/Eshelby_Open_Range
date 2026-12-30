import Newton
import Derivatives

/-! Weak equations for the potentials `N`, `F = ∂₃N`, `∂₃₃H` of a bounded density. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem Test.comp_add {φ : V → ℝ} (h : Test φ) (y : V) : Test (fun z => φ (z + y)) :=
  ⟨h.smooth.comp (contDiff_id.add contDiff_const),
   h.cpt.comp_homeomorph (Homeomorph.addRight y)⟩

theorem pd_comp_add (φ : V → ℝ) (y : V) (j : Fin 3) :
    pd j (fun z => φ (z + y)) = fun z => pd j φ (z + y) := by
  ext z; unfold pd; rw [fderiv_comp_add_right]

theorem El_comp_add (φ : V → ℝ) (y a : V) :
    El a (fun z => φ (z + y)) = fun z => El a φ (z + y) := by
  ext z; unfold El; simp only [pd_comp_add]

theorem pd_comm {φ : V → ℝ} (h : ContDiff ℝ ∞ φ) (i j : Fin 3) : pd i (pd j φ) = pd j (pd i φ) := by
  ext x
  have hs : IsSymmSndFDerivAt ℝ φ x := h.contDiffAt.isSymmSndFDerivAt (by simp)
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have e : ∀ i j : Fin 3, pd i (pd j φ) x = fderiv ℝ (fderiv ℝ φ) x (Pi.single i 1) (Pi.single j 1) := by
    intro i j
    unfold pd
    rw [show (fun x => fderiv ℝ φ x (Pi.single j 1)) = fun x => (fderiv ℝ φ x) ((fun _ => (Pi.single j 1 : V)) x) from rfl,
      fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [e, e]; exact hs _ _

theorem pd_El {φ : V → ℝ} (h : ContDiff ℝ ∞ φ) (a : V) (j : Fin 3) : pd j (El a φ) = El a (pd j φ) := by
  have hs : ∀ i, ContDiff ℝ ∞ (pd i (pd i φ)) := fun i => pd_smooth (pd_smooth h i) i
  ext x
  have h1 : HasFDerivAt (El a φ) (∑ i, a i • fderiv ℝ (pd i (pd i φ)) x) x := by
    unfold El
    exact HasFDerivAt.fun_sum fun i _ =>
      (((hs i).differentiable (by simp) x).hasFDerivAt).const_mul (a i)
  have h2 : pd j (El a φ) x = ∑ i, a i * pd j (pd i (pd i φ)) x := by
    unfold pd at h1 ⊢; rw [h1.fderiv]; simp
  rw [h2]; unfold El
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pd_comm (pd_smooth h i) j i, pd_comm h j i]

theorem shift_deriv {g : V → ℝ} (hg : LocallyIntegrable g volume) (j : Fin 3)
    {φ : V → ℝ} (h : Test φ) :
    HasDerivAt (fun t : ℝ => ∫ z, g z * φ (z - line j 0 t)) (-∫ z, g z * pd j φ z) 0 := by
  obtain ⟨C, B, hC, hB, hbd⟩ := compact_bound (h.pd j).smooth.continuous (h.pd j).cpt
  let K := Metric.closedBall (0:V) (B+1)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hsingle : ‖(Pi.single j 1 : V)‖ = 1 := by rw [Pi.norm_single]; simp
  have hl : ∀ t : ℝ, line j (0:V) t = t • (Pi.single j 1 : V) := fun t => by simp [Pole.line]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure V)) (x₀ := (0:ℝ))
    (s := Metric.ball 0 1)
    (F := fun t z => g z * φ (z - line j 0 t))
    (F' := fun t z => g z * (-pd j φ (z - line j 0 t)))
    (bound := K.indicator fun z => |g z| * C)
    (Metric.ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun t => hg.aestronglyMeasurable.mul
      (h.smooth.continuous.comp (by fun_prop : Continuous fun z : V => z - line j 0 t)).aestronglyMeasurable)
    (by
      have : line j (0:V) 0 = 0 := by simp [Pole.line]
      simp only [this, sub_zero]
      exact mul_tr_integrable hg h.smooth.continuous h.cpt)
    (hg.aestronglyMeasurable.mul (((h.pd j).smooth.continuous.comp
      (by fun_prop : Continuous fun z : V => z - line j 0 0)).neg).aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun z t ht => ?_
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      by_cases hz : z ∈ K
      · rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul, abs_neg]
        gcongr; exact (hbd _).1
      · rw [indicator_of_notMem hz]
        rw [mem_closedBall_zero_iff, not_le] at hz
        rw [(hbd _).2 ?_]
        · simp
        · have h3 : ‖line j (0:V) t‖ = |t| := by rw [hl, norm_smul, hsingle, mul_one, Real.norm_eq_abs]
          have := norm_sub_norm_le z (line j 0 t)
          linarith)
    (((integrable_indicator_iff hK.measurableSet).mpr
      ((hg.integrableOn_isCompact hK).norm.mul_const C)))
    (by
      refine Eventually.of_forall fun z t _ => HasDerivAt.const_mul (g z) ?_
      have h2 : HasDerivAt (fun s : ℝ => z - line j 0 s) (-(Pi.single j 1 : V)) t := by
        simp only [hl]
        have := HasDerivAt.const_sub z ((hasDerivAt_id t).smul_const (Pi.single j 1 : V))
        simpa using this
      have h3 := (h.smooth.differentiable (by simp) (z - line j 0 t)).hasFDerivAt
      refine (h3.comp_hasDerivAt t h2).congr_deriv ?_
      rw [map_neg]; rfl)
  have h0 : line j (0:V) 0 = 0 := by simp [Pole.line]
  have h5 := key.2
  simp only [h0, sub_zero, mul_neg, integral_neg] at h5
  exact h5

/-- integration by parts against a locally integrable kernel -/
theorem kernel_ibp {g g' : V → ℝ} (hg : LocallyIntegrable g volume)
    (hg' : LocallyIntegrable g' volume) (ho : Off g') (j : Fin 3)
    (hd : ∀ x t, line j x t ≠ 0 → HasDerivAt (fun s => g (line j x s)) (g' (line j x t)) t)
    {φ : V → ℝ} (h : Test φ) : ∫ z, g z * pd j φ z = -∫ z, g' z * φ z := by
  have hρ : Density fun y => φ (-y) := by
    obtain ⟨C, B, hC, hB, hbd⟩ := compact_bound h.smooth.continuous h.cpt
    exact ⟨(h.smooth.continuous.comp continuous_neg).measurable, ⟨C, fun y => (hbd (-y)).1⟩,
      h.cpt.comp_homeomorph (Homeomorph.neg V)⟩
  have h1 := Pole.differentiate hρ hg hg' ho j hd 0
  have e : ∀ x : V, ∀ k : V → ℝ, conv (fun y => φ (-y)) k x = ∫ z, k z * φ (z - x) := by
    intro x k
    unfold Pole.conv
    rw [← integral_sub_left_eq_self (fun z => k z * φ (z - x)) volume x]
    congr 1; ext y; congr 2; abel
  simp only [e, sub_zero] at h1
  have h4 := h1.unique (shift_deriv hg j h)
  linarith

/-! ### Kernels -/
def hg (j : Fin 3) (z : V) : ℝ := -z j/(8*Real.pi*R z)
def hh (j : Fin 3) (z : V) : ℝ := -(1/R z - (z j)^2/(R z)^3)/(8*Real.pi)

theorem hgOff (j : Fin 3) : Off (hg j) := by
  intro z hz; have hr := Pole.rpos hz; have hp := Real.pi_pos
  unfold hg; fun_prop (disch := positivity)
theorem hhOff (j : Fin 3) : Off (hh j) := by
  intro z hz; have hr := Pole.rpos hz; have hp := Real.pi_pos
  unfold hh; fun_prop (disch := positivity)
theorem hgLI (j : Fin 3) : LocallyIntegrable (hg j) volume := by
  refine Pole.homogeneous 0 (by norm_num) (hgOff j) (fun z hz a ha => ?_)
  have hr := Pole.rpos hz
  unfold hg; rw [Pole.rs z a ha]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
theorem hhLI (j : Fin 3) : LocallyIntegrable (hh j) volume := by
  refine Pole.homogeneous 1 (by norm_num) (hhOff j) (fun z hz a ha => ?_)
  have hr := Pole.rpos hz
  unfold hh; rw [Pole.rs z a ha]; simp only [Pi.smul_apply, smul_eq_mul]; field_simp

theorem dhg0 (j : Fin 3) (x : V) (t : ℝ) (hx : line j x t ≠ 0) :
    HasDerivAt (fun s => Pole.h (line j x s)) (hg j (line j x t)) t := by
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  have h := (HasDerivAt.fun_neg (GeminiEshelbyV4.dr j x t hx)).div_const (8*Real.pi)
  refine h.congr_deriv ?_
  unfold hg; field_simp

theorem dhh0 (j : Fin 3) (x : V) (t : ℝ) (hx : line j x t ≠ 0) :
    HasDerivAt (fun s => hg j (line j x s)) (hh j (line j x t)) t := by
  have hr := Pole.rpos hx
  have hp := Real.pi_pos
  have hnum : HasDerivAt (fun s => -(line j x s j)) (-1 : ℝ) t := by
    simpa using (GeminiEshelbyV4.coord j j x t).fun_neg
  have hden := (GeminiEshelbyV4.dr j x t hx).const_mul (8 * Real.pi)
  refine (HasDerivAt.fun_div hnum hden (by positivity)).congr_deriv ?_
  unfold hh; field_simp; ring

theorem hh_sum {z : V} (hz : z ≠ 0) : hh 0 z + hh 1 z + hh 2 z = Pole.n z := by
  have hr := Pole.rpos hz
  have hp := Real.pi_pos
  have hs : (R z)^2 = z 0^2 + z 1^2 + z 2^2 := R_sq z
  unfold hh Pole.n
  field_simp
  linear_combination (-4:ℝ) * hs

theorem n_El {φ : V → ℝ} (h : Test φ) : ∫ z, Pole.n z * El 1 φ z = φ 0 := by
  have h0 := newton0 h
  have hp := Real.pi_pos
  have : ∀ z, Pole.n z * El 1 φ z = -(1/(4*Real.pi)) * (1/R z * El 1 φ z) := by
    intro z; unfold Pole.n
    by_cases hr : R z = 0
    · simp [hr]
    · field_simp
  simp only [this]
  rw [integral_const_mul, h0]; field_simp

theorem h_El {φ : V → ℝ} (h : Test φ) : ∫ z, Pole.h z * El 1 φ z = ∫ z, Pole.n z * φ z := by
  have hi : ∀ j, Integrable fun z => Pole.h z * pd j (pd j φ) z := fun j =>
    mul_tr_integrable Pole.hLI ((h.pd j).pd j).smooth.continuous ((h.pd j).pd j).cpt
  have hi2 : ∀ j, Integrable fun z => hh j z * φ z := fun j =>
    mul_tr_integrable (hhLI j) h.smooth.continuous h.cpt
  have e : ∀ j, ∫ z, Pole.h z * pd j (pd j φ) z = ∫ z, hh j z * φ z := by
    intro j
    rw [kernel_ibp Pole.hLI (hgLI j) (hgOff j) j (dhg0 j) (h.pd j),
      kernel_ibp (hgLI j) (hhLI j) (hhOff j) j (dhh0 j) h, neg_neg]
  have e1 : ∀ z, Pole.h z * El 1 φ z = Pole.h z * pd 0 (pd 0 φ) z + Pole.h z * pd 1 (pd 1 φ) z
      + Pole.h z * pd 2 (pd 2 φ) z := by
    intro z; unfold El; rw [Fin.sum_univ_three]; simp only [Pi.one_apply]; ring
  simp only [e1]
  have q1 := integral_add ((hi 0).add (hi 1)) (hi 2)
  have q2 := integral_add (hi 0) (hi 1)
  have q3 := integral_add ((hi2 0).add (hi2 1)) (hi2 2)
  have q4 := integral_add (hi2 0) (hi2 1)
  simp only [Pi.add_apply] at q1 q3
  rw [q1, q2, e, e, e, ← q4, ← q3]
  apply integral_congr_ae
  filter_upwards [(volume : Measure V).ae_ne 0] with z hz
  rw [← hh_sum hz]; ring

/-! ### Fubini -/
theorem conv_pair {ρ : V → ℝ} (hρ : Density ρ) {k : V → ℝ} (hk : LocallyIntegrable k volume)
    {ψ : V → ℝ} (hc : Continuous ψ) (hs : HasCompactSupport ψ) :
    ∫ x, conv ρ k x * ψ x = ∫ y, ρ y * ∫ z, k z * ψ (z + y) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun x y : V => k (x - y) * ρ y * ψ x)
      ((volume : Measure V).prod volume) := by
    have h1 : AEStronglyMeasurable (fun p : V × V => k (p.1 - p.2)) ((volume : Measure V).prod volume) :=
      hk.aestronglyMeasurable.comp_quasiMeasurePreserving
        (quasiMeasurePreserving_sub_of_right_invariant volume volume)
    exact (h1.mul (hρ.meas.comp measurable_snd).aestronglyMeasurable).mul
      (hc.comp continuous_fst).aestronglyMeasurable
  have hi : Integrable (Function.uncurry fun x y : V => k (x - y) * ρ y * ψ x)
      ((volume : Measure V).prod volume) := by
    rw [integrable_prod_iff hm]
    constructor
    · refine Eventually.of_forall fun x => ?_
      have := Integrable.mul_const (Pole.absolute hρ hk x) (ψ x)
      exact this
    · have e : (fun x => ∫ y, ‖Function.uncurry (fun x y : V => k (x - y) * ρ y * ψ x) (x, y)‖) =
          fun x => (∫ y, ‖k (x - y) * ρ y‖) * ‖ψ x‖ := by
        ext x; rw [← integral_mul_const]; congr 1; ext y; exact norm_mul _ _
      rw [e]
      exact ((Pole.convNorm hρ hk).mul hc.norm).integrable_of_hasCompactSupport hs.norm.mul_left
  have hsw := integral_integral_swap hi
  unfold Pole.conv
  simp only [← integral_mul_const]
  rw [hsw]
  congr 1; ext y
  rw [← integral_const_mul, ← integral_add_right_eq_self (fun x => k (x - y) * ρ y * ψ x) y]
  congr 1; ext z; rw [add_sub_cancel_right]; ring

variable {ρ : V → ℝ} (hρ : Density ρ) {φ : V → ℝ} (h : Test φ)
include hρ h

theorem conv_n_El : ∫ x, conv ρ Pole.n x * El 1 φ x = ∫ y, ρ y * φ y := by
  rw [conv_pair hρ Pole.nLI (h.el 1).1 (h.el 1).2]
  congr 1; ext y; congr 1
  have := n_El (h.comp_add y)
  rw [El_comp_add, zero_add] at this; exact this

theorem conv_f_El : ∫ x, conv ρ Pole.f x * El 1 φ x = -∫ y, ρ y * pd 2 φ y := by
  rw [conv_pair hρ Pole.fLI (h.el 1).1 (h.el 1).2, ← integral_neg]
  congr 1; ext y; rw [← mul_neg]; congr 1
  have ht := h.comp_add y
  have hE : Test (El 1 φ) := by
    refine ⟨?_, (h.el 1).2⟩
    unfold El; exact ContDiff.sum fun j _ => contDiff_const.mul ((h.pd j).pd j).smooth
  have h1 := kernel_ibp Pole.nLI Pole.fLI Pole.fOff 2 GeminiEshelbyV4.dn (hE.comp_add y)
  rw [pd_comp_add, pd_El h.smooth] at h1
  have h2 := n_El ((h.pd 2).comp_add y)
  rw [El_comp_add, zero_add] at h2
  rw [h2] at h1; linarith

theorem conv_f_pd : ∫ x, conv ρ Pole.f x * φ x = -∫ x, conv ρ Pole.n x * pd 2 φ x := by
  rw [conv_pair hρ Pole.fLI h.smooth.continuous h.cpt,
    conv_pair hρ Pole.nLI (h.pd 2).smooth.continuous (h.pd 2).cpt, ← integral_neg]
  congr 1; ext y; rw [← mul_neg]; congr 1
  have h1 := kernel_ibp Pole.nLI Pole.fLI Pole.fOff 2 GeminiEshelbyV4.dn (h.comp_add y)
  rw [pd_comp_add] at h1
  linarith

theorem conv_h2_El : ∫ x, conv ρ Pole.h2 x * El 1 φ x = -∫ x, conv ρ Pole.f x * pd 2 φ x := by
  rw [conv_f_pd hρ (h.pd 2), neg_neg, conv_pair hρ Pole.h2LI (h.el 1).1 (h.el 1).2,
    conv_pair hρ Pole.nLI ((h.pd 2).pd 2).smooth.continuous ((h.pd 2).pd 2).cpt]
  congr 1; ext y; congr 1
  have hE : Test (El 1 φ) := by
    refine ⟨?_, (h.el 1).2⟩
    unfold El; exact ContDiff.sum fun j _ => contDiff_const.mul ((h.pd j).pd j).smooth
  have a1 := kernel_ibp Pole.hLI Pole.h1LI Pole.h1Off 2 GeminiEshelbyV4.dh ((hE.pd 2).comp_add y)
  have a2 := kernel_ibp Pole.h1LI Pole.h2LI Pole.h2Off 2 GeminiEshelbyV4.dh1 (hE.comp_add y)
  rw [pd_comp_add] at a1 a2
  have a3 := h_El (((h.pd 2).pd 2).comp_add y)
  rw [El_comp_add, ← pd_El (h.pd 2).smooth, ← pd_El h.smooth] at a3
  linarith

/-- `T = K/c`: `ΔTρ = -ρ + (1/c) ∂₃Fρ` in weak form -/
theorem conv_k_El (c : ℝ) : ∫ x, conv ρ (Pole.k c) x * El 1 φ x =
    -(∫ x, conv ρ Pole.f x * pd 2 φ x) - c * ∫ y, ρ y * φ y := by
  have e : ∀ x, conv ρ (Pole.k c) x * El 1 φ x =
      conv ρ Pole.h2 x * El 1 φ x - c * (conv ρ Pole.n x * El 1 φ x) := by
    intro x
    have : conv ρ (Pole.k c) x = conv ρ Pole.h2 x - c * conv ρ Pole.n x := by
      unfold Pole.conv
      simp only [Pole.k, sub_mul, mul_assoc]
      rw [integral_sub (Pole.absolute hρ Pole.h2LI x) ((Pole.absolute hρ Pole.nLI x).const_mul c),
        integral_const_mul]
    rw [this]; ring
  simp only [e]
  have i1 : Integrable fun x => conv ρ Pole.h2 x * El 1 φ x :=
    ((Pole.contConv hρ Pole.h2LI).mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  have i2 : Integrable fun x => conv ρ Pole.n x * El 1 φ x :=
    ((Pole.contConv hρ Pole.nLI).mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  rw [integral_sub i1 (i2.const_mul c), integral_const_mul, conv_h2_El hρ h, conv_n_El hρ h]

end OpenRange
