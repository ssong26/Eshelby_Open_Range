import Pot
import Mathlib.Analysis.Real.Pi.Bounds
import InteriorAffine

/-! From the potentials of an inclusion to the system of Lemma 4.1, the sign of `∂₃w`,
    monotonicity along the axis, and subharmonicity of `Θ`. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff Matrix
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

def chi (Ω : Set V) : V → ℝ := Ω.indicator (1 : V → ℝ)

theorem chi_density {Ω : Set V} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) : Density (chi Ω) :=
  GeminiEshelbyV4.indicator_density hm hb

theorem chi_int {Ω : Set V} (hm : MeasurableSet Ω) (g : V → ℝ) : ∫ y, chi Ω y * g y = ∫ y in Ω, g y := by
  rw [← integral_indicator hm]; congr 1; ext y
  by_cases h : y ∈ Ω <;> simp [chi, h]

/-! ### Quadratic polynomials -/
def quad (A : Matrix (Fin 3) (Fin 3) ℝ) (b : V) (d : ℝ) (x : V) : ℝ := x ⬝ᵥ (A *ᵥ x) + b ⬝ᵥ x + d

theorem quad_smooth (A : Matrix (Fin 3) (Fin 3) ℝ) (b : V) (d : ℝ) : ContDiff ℝ ∞ (quad A b d) := by
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : V => x j) := fun j =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff
  unfold quad dotProduct Matrix.mulVec dotProduct
  exact ((ContDiff.sum fun i _ => (hp i).mul (ContDiff.sum fun j _ => contDiff_const.mul (hp j))).add
    (ContDiff.sum fun i _ => contDiff_const.mul (hp i))).add contDiff_const

theorem pd_line {g : V → ℝ} (hg : ContDiff ℝ ∞ g) (j : Fin 3) (x : V) {g' : ℝ}
    (h : HasDerivAt (fun t : ℝ => g (x + t • Pi.single j 1)) g' 0) : pd j g x = g' := by
  have h2 : HasDerivAt (fun t : ℝ => x + t • (Pi.single j 1 : V)) (Pi.single j 1) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single j 1 : V)).const_add x
  have h3 : HasFDerivAt g (fderiv ℝ g x) (x + (0:ℝ) • (Pi.single j 1 : V)) := by
    rw [zero_smul, add_zero]; exact (hg.differentiable (by simp) x).hasFDerivAt
  exact (h3.comp_hasDerivAt (0:ℝ) h2).unique h

theorem pd_quad (A : Matrix (Fin 3) (Fin 3) ℝ) (b : V) (d : ℝ) (j : Fin 3) (x : V) :
    pd j (quad A b d) x = (A *ᵥ x) j + (x ᵥ* A) j + b j := by
  apply pd_line (quad_smooth A b d)
  have e : (fun t : ℝ => quad A b d (x + t • Pi.single j 1)) = fun t =>
      quad A b d x + t * ((A *ᵥ x) j + (x ᵥ* A) j + b j) + t^2 * A j j := by
    ext t
    unfold quad
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, Matrix.mulVec_single_one, single_dotProduct,
      dotProduct_single, one_mul, mul_one]
    have h1 : x ⬝ᵥ A.col j = (x ᵥ* A) j := rfl
    rw [h1]; simp; ring
  rw [e]
  have := (((hasDerivAt_id (0:ℝ)).mul_const ((A *ᵥ x) j + (x ᵥ* A) j + b j)).const_add (quad A b d x)).add
    ((hasDerivAt_pow 2 (0:ℝ)).mul_const (A j j))
  refine HasDerivAt.congr_deriv (f := fun t => _) this ?_
  simp

theorem El_quad (A : Matrix (Fin 3) (Fin 3) ℝ) (b : V) (d : ℝ) (x : V) : El 1 (quad A b d) x = 2*A.trace := by
  unfold El
  have h : ∀ j, pd j (pd j (quad A b d)) x = 2*A j j := by
    intro j
    apply pd_line (pd_smooth (quad_smooth A b d) j)
    have e : (fun t : ℝ => pd j (quad A b d) (x + t • Pi.single j 1)) = fun t =>
        pd j (quad A b d) x + t * (2*A j j) := by
      ext t
      rw [pd_quad, pd_quad]
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_vecMul, Matrix.smul_vecMul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.single_one_vecMul,
        Matrix.col_apply, Matrix.row_apply]
      ring
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (2*A j j)).const_add (pd j (quad A b d) x)
  simp only [h, Matrix.trace, Matrix.diag_apply, Pi.one_apply, one_mul, Finset.mul_sum]

theorem quad_El (A : Matrix (Fin 3) (Fin 3) ℝ) (b : V) (d : ℝ) {φ : V → ℝ} (h : Test φ) :
    ∫ x, quad A b d x * El 1 φ x = 2*A.trace * ∫ x, φ x := by
  rw [ibp_El (quad_smooth A b d) h]; simp only [El_quad]; rw [integral_const_mul]

theorem aff_pd (b : V) (d : ℝ) {φ : V → ℝ} (h : Test φ) (j : Fin 3) :
    ∫ x, quad 0 b d x * pd j φ x = -(b j * ∫ x, φ x) := by
  rw [ibp_smooth (quad_smooth 0 b d) h]
  simp only [pd_quad, Matrix.zero_mulVec, Matrix.vecMul_zero, Pi.zero_apply, zero_add]
  rw [integral_const_mul]

theorem quad_aff (b : V) (d : ℝ) (x : V) : quad 0 b d x = b ⬝ᵥ x + d := by simp [quad]

/-! ### Far field -/
theorem norm_le_R (z : V) : ‖z‖ ≤ R z := by
  rw [pi_norm_le_iff_of_nonneg (show 0 ≤ R z from Real.sqrt_nonneg _)]
  intro j
  rw [Real.norm_eq_abs]
  exact Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (z j)^2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ j))

theorem coord_le_R (z : V) (j : Fin 3) : |z j| ≤ R z := (norm_le_pi_norm z j).trans (norm_le_R z)

theorem f_bound {z : V} (hz : z ≠ 0) : |Pole.f z| ≤ 1/(R z)^2 := by
  have hr := Pole.rpos hz
  have hp : 3 < Real.pi := Real.pi_gt_three
  unfold Pole.f
  rw [abs_div, abs_of_pos (by positivity : 0 < 4*Real.pi*(R z)^3), div_le_div_iff₀ (by positivity) (by positivity)]
  have := coord_le_R z 2
  have h3 : 0 < (R z)^3 := by positivity
  calc abs (z 2) * (R z)^2 ≤ R z*(R z)^2 := by gcongr
    _ = 1*(R z)^3 := by ring
    _ ≤ 1*(4*Real.pi*(R z)^3) := by nlinarith

theorem df_bound {z : V} (hz : z ≠ 0) : |GeminiEshelbyV4.df 2 z| ≤ 1/(R z)^3 := by
  have hr := Pole.rpos hz
  have hp : 3 < Real.pi := Real.pi_gt_three
  have e : GeminiEshelbyV4.df 2 z = ((R z)^2 - 3*(z 2)^2)/(4*Real.pi*(R z)^5) := by
    unfold GeminiEshelbyV4.df; simp; field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 4*Real.pi*(R z)^5), div_le_div_iff₀ (by positivity) (by positivity)]
  have h2 : (z 2)^2 ≤ (R z)^2 := by rw [← sq_abs (z 2)]; gcongr; exact coord_le_R z 2
  have h1 : |(R z)^2 - 3*(z 2)^2| ≤ 2*(R z)^2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z 2)]
  have h5 : 0 < (R z)^5 := by positivity
  calc abs ((R z)^2 - 3*(z 2)^2) * (R z)^3 ≤ 2*(R z)^2*(R z)^3 := by gcongr
    _ = 2*(R z)^5 := by ring
    _ ≤ 1*(4*Real.pi*(R z)^5) := by nlinarith

theorem conv_far {Ω : Set V} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {k : V → ℝ} (n : ℕ)
    (hn : n ≠ 0) (hk : ∀ z, z ≠ 0 → |k z| ≤ 1/(R z)^n) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ, 0 < ρ ∧ ∀ x, ρ ≤ ‖x‖ → |conv (chi Ω) k x| ≤ ε := by
  obtain ⟨B, hB, hΩB⟩ := hb.subset_closedBall_lt 0 0
  let m := volume.real Ω
  have hm0 : 0 ≤ m := measureReal_nonneg
  have hfin : volume Ω ≠ ⊤ := hb.measure_lt_top.ne
  let D := max 1 ((m+1)/ε)
  have hD : 0 < D := by positivity
  refine ⟨B + D, by positivity, fun x hx => ?_⟩
  have e : conv (chi Ω) k x = ∫ y in Ω, k (x - y) := by
    rw [← chi_int hm]; unfold Pole.conv; congr 1; ext y; ring
  have hbd : ∀ y ∈ Ω, ‖k (x - y)‖ ≤ 1/D := by
    intro y hy
    have h1 := mem_closedBall_zero_iff.mp (hΩB hy)
    have h2 : D ≤ ‖x - y‖ := by have := norm_sub_norm_le x y; linarith
    have h3 : x - y ≠ 0 := norm_pos_iff.mp (hD.trans_le h2)
    have h4 : D ≤ R (x-y) := h2.trans (norm_le_R _)
    refine (hk _ h3).trans ?_
    have h5 : D ≤ D^n := le_self_pow₀ (le_max_left _ _) hn
    gcongr
    exact h5.trans (by gcongr)
  rw [e, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hfin.lt_top hbd).trans ?_
  change 1/D * m ≤ ε
  rw [one_div_mul_eq_div, div_le_iff₀ hD]
  have : (m+1)/ε ≤ D := le_max_right _ _
  rw [div_le_iff₀ hε] at this
  linarith

/-- the vertical derivative of `F` off the closure -/
theorem F_deriv {Ω : Set V} (hm : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {x : V}
    (hx : x ∉ closure Ω) : HasDerivAt (fun t : ℝ => conv (chi Ω) Pole.f (x + t • ez))
      (conv (chi Ω) (GeminiEshelbyV4.df 2) x) 0 := by
  have h := GeminiEshelbyV4.conv_hasDerivAt_off_support (chi_density hm hb) Pole.fOff (GeminiEshelbyV4.dfOff 2)
    (isClosed_closure (s := Ω)).isOpen_compl (fun y hy => by
      simp only [chi]; exact indicator_of_notMem (fun h => hy (subset_closure h)) _)
    2 (GeminiEshelbyV4.hasDerivAt_f 2) (x := x) hx
  exact h

/-! ### Monotonicity along the axis -/
theorem Sys.vert {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) {β : ℝ} (hβ : 0 ≤ β)
    (hd : ∀ x ∉ closure Ω, d3 w x ≤ β) (x : V) {s : ℝ} (hs : 0 ≤ s) :
    w (x + s • ez) - w x ≤ β * s := by
  let g : ℝ → ℝ := fun τ => w (x + τ • ez)
  have hgc : Continuous g := H.cont.comp (by fun_prop)
  have hO : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  have hOU : ∀ z ∈ (closure Ω)ᶜ, z ∉ Ω := fun z hz h => hz (subset_closure h)
  -- on an interval that misses the closure
  have hfree : ∀ a b, a ≤ b → (∀ τ ∈ Ioo a b, x + τ • ez ∉ closure Ω) → g b - g a ≤ β*(b-a) := by
    intro a b hab hmiss
    have hder : ∀ τ ∈ Ioo a b, HasDerivAt g (d3 w (x + τ • ez)) τ := by
      intro τ hτ
      obtain ⟨s, hs, h⟩ := H.d3_has hO hOU (hmiss τ hτ)
      have h1 := (h s hs le_rfl).2.1
      have h2 : HasDerivAt (fun σ : ℝ => σ - τ) 1 τ := (hasDerivAt_id τ).sub_const τ
      have h3 : HasDerivAt (fun σ : ℝ => w (x + τ • ez + σ • ez)) (d3 w (x + τ • ez)) (τ - τ) := by
        rw [sub_self]; exact h1
      have h4 := HasDerivAt.comp (h₂ := fun σ : ℝ => w (x + τ • ez + σ • ez)) (h := fun σ : ℝ => σ - τ) τ h3 h2
      rw [mul_one] at h4
      refine h4.congr_of_eventuallyEq (Eventually.of_forall fun σ => ?_)
      simp only [g, Function.comp]
      rw [add_assoc, ← add_smul, add_sub_cancel]
    refine (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hgc.continuousOn ?_ ?_
      a (left_mem_Icc.mpr hab) b (right_mem_Icc.mpr hab) hab
    · rw [interior_Icc]; exact fun τ hτ => (hder τ hτ).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]; intro τ hτ; rw [(hder τ hτ).deriv]; exact hd _ (hmiss τ hτ)
  have hg0 : g 0 = w x := by simp [g]
  rw [← hg0]; change g s - g 0 ≤ β*s
  let S := Icc 0 s ∩ {τ : ℝ | x + τ • ez ∈ closure Ω}
  have hS : IsCompact S := isCompact_Icc.inter_right
    (isClosed_closure.preimage (by fun_prop : Continuous fun τ : ℝ => x + τ • ez))
  rcases S.eq_empty_or_nonempty with h0 | hne
  · have := hfree 0 s hs (fun τ hτ h => by
      have : τ ∈ S := ⟨⟨hτ.1.le, hτ.2.le⟩, h⟩
      rw [h0] at this; exact this)
    simpa using this
  · obtain ⟨a, ha, hmin⟩ := hS.exists_isLeast hne
    obtain ⟨b, hb, hmax⟩ := hS.exists_isGreatest hne
    have h1 := hfree 0 a ha.1.1 (fun τ hτ h => by
      have : a ≤ τ := hmin ⟨⟨hτ.1.le, hτ.2.le.trans ha.1.2⟩, h⟩
      exact absurd hτ.2 (not_lt.mpr this))
    have h2 := hfree b s hb.1.2 (fun τ hτ h => by
      have : τ ≤ b := hmax ⟨⟨hb.1.1.trans hτ.1.le, hτ.2.le⟩, h⟩
      exact absurd hτ.1 (not_lt.mpr this))
    have h3 : g a = 0 := H.zero_closure ha.2
    have h4 : g b = 0 := H.zero_closure hb.2
    have h5 : a ≤ b := hmin hb
    nlinarith

/-- a function that does not increase along the axis has `∂₃w ≤ 0` weakly -/
theorem mono_weak {w : V → ℝ} (hw : Continuous w)
    (hmono : ∀ x : V, ∀ s : ℝ, 0 ≤ s → w (x + s • ez) ≤ w x) {φ : V → ℝ} (h : Test φ)
    (h0 : ∀ x, 0 ≤ φ x) : 0 ≤ ∫ x, w x * pd 2 φ x := by
  have hd := shift_deriv hw.locallyIntegrable 2 h
  have hl : ∀ t : ℝ, line 2 (0:V) t = t • ez := fun t => by simp [Pole.line, ez]
  simp only [hl] at hd
  have hlim := hd.tendsto_slope_zero_right
  have : -∫ z, w z * pd 2 φ z ≤ 0 := by
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : (0:ℝ) < t := ht
    rw [smul_eq_mul]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    simp only [zero_add, zero_smul, sub_zero]
    rw [sub_nonpos, ← integral_add_right_eq_self _ (t • ez)]
    simp only [add_sub_cancel_right]
    have hc := h.smooth.continuous
    apply integral_mono
    · exact (by fun_prop : Continuous fun z => w (z + t • ez) * φ z).integrable_of_hasCompactSupport h.cpt.mul_left
    · exact (hw.mul hc).integrable_of_hasCompactSupport h.cpt.mul_left
    · exact fun z => mul_le_mul_of_nonneg_right (hmono z t ht0.le) (h0 z)
  linarith

/-! ### The system for `w = F - l` -/
section
variable {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : V} {d : ℝ}
  (hF : ∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d)
include ho hb hF

theorem sys_of_affine : Sys Ω (fun x => conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) := by
  have hρ := chi_density ho.measurableSet hb
  have hcF := Pole.contConv hρ Pole.fLI
  refine ⟨ho.measurableSet, hcF.sub (by unfold dotProduct; fun_prop), fun x hx => sub_eq_zero.mpr (hF x hx), ?_⟩
  intro φ h
  have i1 : Integrable fun x => conv (chi Ω) Pole.f x * El 1 φ x :=
    (hcF.mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  have i2 : Integrable fun x => quad 0 p d x * El 1 φ x :=
    ((quad_smooth 0 p d).continuous.mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  have e : ∀ z, (conv (chi Ω) Pole.f z - (p ⬝ᵥ z + d)) * El 1 φ z =
      conv (chi Ω) Pole.f z * El 1 φ z - quad 0 p d z * El 1 φ z := fun z => by rw [quad_aff]; ring
  simp only [e]
  rw [integral_sub i1 i2, conv_f_El hρ h, quad_El 0 p d h, chi_int ho.measurableSet]
  simp

theorem w_d3 {x : V} (hx : x ∉ closure Ω) : d3 (fun x => conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) x =
    conv (chi Ω) (GeminiEshelbyV4.df 2) x - p 2 := by
  have h1 := F_deriv ho.measurableSet hb hx
  have h2 : HasDerivAt (fun t : ℝ => p ⬝ᵥ (x + t • ez) + d) (p 2) 0 := by
    have e : (fun t : ℝ => p ⬝ᵥ (x + t • ez) + d) = fun t => (p ⬝ᵥ x + d) + t * p 2 := by
      ext t; rw [dotProduct_add, dotProduct_smul]; simp [ez]; ring
    rw [e]
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p 2)).const_add (p ⬝ᵥ x + d)
  exact (h1.sub h2).deriv

theorem w_far {β : ℝ} (hβ : -p 2 < β) : ∃ ρ, ∀ x, ρ ≤ ‖x‖ →
    d3 (fun x => conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) x ≤ β := by
  obtain ⟨ρ, _, hρ⟩ := conv_far ho.measurableSet hb 3 (by norm_num) (fun z hz => df_bound hz)
    (show 0 < β + p 2 by linarith)
  obtain ⟨B, hB, hΩB⟩ := hb.closure.subset_closedBall_lt 0 0
  refine ⟨max ρ (B+1), fun x hx => ?_⟩
  have h1 : x ∉ closure Ω := fun h => by
    have := mem_closedBall_zero_iff.mp (hΩB h)
    linarith [(le_max_right ρ (B+1)).trans hx]
  rw [w_d3 ho hb hF h1]
  have := (abs_le.mp (hρ x ((le_max_left _ _).trans hx))).2
  linarith

theorem alpha_pos (hL : LipDom Ω) (hn : Ω.Nonempty) : 0 < p 2 := by
  by_contra hcon
  rw [not_lt] at hcon
  have H := sys_of_affine ho hb hF
  have hd : ∀ x ∉ closure Ω, d3 (fun x => conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) x ≤ -p 2 := by
    intro x hx
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨ρ, hρ⟩ := w_far ho hb hF (show -p 2 < -p 2 + ε by linarith)
    exact H.d3_le_far ho hb hL hn (by linarith) hρ x hx
  -- `F` decreases along the axis and vanishes at both ends
  have hmono : ∀ x : V, ∀ s : ℝ, 0 ≤ s → conv (chi Ω) Pole.f (x + s • ez) ≤ conv (chi Ω) Pole.f x := by
    intro x s hs
    have := H.vert (by linarith : 0 ≤ -p 2) hd x hs
    have e : p ⬝ᵥ (x + s • ez) = p ⬝ᵥ x + s * p 2 := by
      rw [dotProduct_add, dotProduct_smul]; simp [ez]
    rw [e] at this
    linarith
  have hnorm : ∀ x : V, ∀ s : ℝ, |s| - ‖x‖ ≤ ‖x + s • ez‖ := by
    intro x s
    have h1 : ‖s • ez‖ = |s| := by rw [norm_smul, ez_norm, mul_one, Real.norm_eq_abs]
    have h2 := norm_sub_norm_le (s • ez) (-x)
    rw [sub_neg_eq_add, norm_neg, h1, add_comm (s • ez)] at h2
    exact h2
  have hzero : ∀ x, conv (chi Ω) Pole.f x = 0 := by
    intro x
    have hsmall : ∀ ε > 0, |conv (chi Ω) Pole.f x| ≤ ε := by
      intro ε hε
      obtain ⟨ρ, hρ0, hρ⟩ := conv_far ho.measurableSet hb 2 (by norm_num) (fun z hz => f_bound hz) hε
      let s := ρ + ‖x‖
      have hs : 0 ≤ s := by positivity
      have a1 := hmono x s hs
      have a2 := hmono (x + (-s) • ez) s hs
      rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at a2
      have a3 := hρ (x + s • ez) (by have := hnorm x s; rw [abs_of_nonneg hs] at this; simp only [s] at *; linarith)
      have a4 := hρ (x + (-s) • ez) (by have := hnorm x (-s); rw [abs_neg, abs_of_nonneg hs] at this; simp only [s] at *; linarith)
      rw [abs_le] at a3 a4 ⊢
      constructor <;> linarith
    exact abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => by simpa using hsmall ε hε) (abs_nonneg _))
  -- test with `z₃` times a cutoff
  obtain ⟨B, hB, hΩB⟩ := hb.subset_closedBall_lt 0 0
  let f : ContDiffBump (0 : V) := ⟨B+1, B+2, by positivity, by linarith⟩
  let φ : V → ℝ := fun z => z 2 * f z
  have hφ : Test φ := ⟨(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).contDiff.mul f.contDiff,
    f.hasCompactSupport.mul_left⟩
  have h1 := conv_f_El (chi_density ho.measurableSet hb) hφ
  simp only [hzero, zero_mul, integral_zero] at h1
  rw [chi_int ho.measurableSet] at h1
  have h2 : ∫ y in Ω, pd 2 φ y = volume.real Ω := by
    rw [setIntegral_congr_fun ho.measurableSet (g := fun _ => (1:ℝ))]
    · simp
    · intro y hy
      have hyB := mem_closedBall_zero_iff.mp (hΩB hy)
      have he : φ =ᶠ[𝓝 y] fun z => z 2 := by
        filter_upwards [Metric.ball_mem_nhds y one_pos] with z hz
        have : z ∈ Metric.closedBall (0:V) f.rIn := by
          rw [mem_closedBall_zero_iff]
          rw [mem_ball_iff_norm] at hz
          have := norm_sub_norm_le z y
          change ‖z‖ ≤ B+1; linarith
        simp only [φ]; rw [f.one_of_mem_closedBall this, mul_one]
      change pd 2 φ y = 1
      unfold pd
      rw [he.fderiv_eq]
      have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2).hasFDerivAt (x := y)
      rw [show (fun z : V => z 2) = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) from rfl, this.fderiv]
      simp
  rw [h2] at h1
  have h3 : 0 < volume.real Ω := by
    rw [measureReal_def, ENNReal.toReal_pos_iff]
    exact ⟨ho.measure_pos volume hn, hb.measure_lt_top⟩
  linarith

/-- **Lemma 4.1** for `w = Fχ_Ω - l`: `w` does not increase along the axis. -/
theorem w_mono (hL : LipDom Ω) (hn : Ω.Nonempty) (x : V) {s : ℝ} (hs : 0 ≤ s) :
    conv (chi Ω) Pole.f (x + s • ez) - (p ⬝ᵥ (x + s • ez) + d) ≤ conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d) := by
  have H := sys_of_affine ho hb hF
  obtain ⟨ρ, hρ⟩ := w_far ho hb hF (show -p 2 < 0 by linarith [alpha_pos ho hb hF hL hn])
  have := H.vert le_rfl (H.d3_le_far ho hb hL hn le_rfl hρ) x hs
  linarith

/-- weak form of `∂₃w ≤ 0` -/
theorem w_weak (hL : LipDom Ω) (hn : Ω.Nonempty) {φ : V → ℝ} (h : Test φ) (h0 : ∀ x, 0 ≤ φ x) :
    0 ≤ ∫ x, (conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) * pd 2 φ x := by
  have H := sys_of_affine ho hb hF
  have hmono := fun (x : V) (s : ℝ) hs => w_mono ho hb hF hL hn x (s := s) hs
  exact mono_weak H.cont hmono h h0

end
end OpenRange
