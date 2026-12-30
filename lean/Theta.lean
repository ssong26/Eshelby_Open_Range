import Link

/-! `Θ = Tχ_Ω + q` is subharmonic (Lemma 4.2 of the paper). -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff Matrix
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

/-- `Tρ = Kρ/c` -/
def TT (c : ℝ) (ρ : V → ℝ) (x : V) : ℝ := conv ρ (Pole.k c) x / c

theorem TT_cont {ρ : V → ℝ} (hρ : Density ρ) (c : ℝ) : Continuous (TT c ρ) :=
  (Pole.contConv hρ (Pole.kLI c)).div_const c

theorem TT_El {ρ : V → ℝ} (hρ : Density ρ) {c : ℝ} (hc : c ≠ 0) {φ : V → ℝ} (h : Test φ) :
    ∫ x, TT c ρ x * El 1 φ x = -c⁻¹ * (∫ x, conv ρ Pole.f x * pd 2 φ x) - ∫ y, ρ y * φ y := by
  have e : ∀ x, TT c ρ x * El 1 φ x = c⁻¹ * (conv ρ (Pole.k c) x * El 1 φ x) := fun x => by
    unfold TT; ring
  simp only [e]
  rw [integral_const_mul, conv_k_El hρ h]; field_simp

section
variable {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {p : V} {d : ℝ}
  (hF : ∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d)
  {c : ℝ} (hc : c ≠ 0) {A : Matrix (Fin 3) (Fin 3) ℝ} {b : V} {e : ℝ}

include ho hb hF hc in
theorem theta_eq {φ : V → ℝ} (h : Test φ) :
    ∫ x, (TT c (chi Ω) x + quad A b e x) * El 1 φ x =
      -c⁻¹ * (∫ x, (conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) * pd 2 φ x) +
        (p 2/c + 2*A.trace) * (∫ x, φ x) - ∫ x in Ω, φ x := by
  have hρ := chi_density ho.measurableSet hb
  have i1 : Integrable fun x => TT c (chi Ω) x * El 1 φ x :=
    ((TT_cont hρ c).mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  have i2 : Integrable fun x => quad A b e x * El 1 φ x :=
    ((quad_smooth A b e).continuous.mul (h.el 1).1).integrable_of_hasCompactSupport (h.el 1).2.mul_left
  have i3 : Integrable fun x => conv (chi Ω) Pole.f x * pd 2 φ x :=
    ((Pole.contConv hρ Pole.fLI).mul (h.pd 2).smooth.continuous).integrable_of_hasCompactSupport (h.pd 2).cpt.mul_left
  have i4 : Integrable fun x => quad 0 p d x * pd 2 φ x :=
    ((quad_smooth 0 p d).continuous.mul (h.pd 2).smooth.continuous).integrable_of_hasCompactSupport (h.pd 2).cpt.mul_left
  have e1 : ∀ x, (TT c (chi Ω) x + quad A b e x) * El 1 φ x =
      TT c (chi Ω) x * El 1 φ x + quad A b e x * El 1 φ x := fun x => by ring
  have e2 : ∀ x, (conv (chi Ω) Pole.f x - (p ⬝ᵥ x + d)) * pd 2 φ x =
      conv (chi Ω) Pole.f x * pd 2 φ x - quad 0 p d x * pd 2 φ x := fun x => by rw [quad_aff]; ring
  simp only [e1, e2]
  rw [integral_add i1 i2, integral_sub i3 i4, TT_El hρ hc h, quad_El A b e h, aff_pd p d h,
    chi_int ho.measurableSet]
  field_simp; ring

variable (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0)

include ho hb hF hc hK in
/-- the trace identity `tr Q = 1 + γα` -/
theorem theta_trace (hn : Ω.Nonempty) : p 2/c + 2*A.trace = 1 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨s, hs, hsΩ⟩ := Metric.isOpen_iff.mp ho x hx
  let f : ContDiffBump x := ⟨s/4, s/2, by positivity, by linarith⟩
  have hf : Test f := ⟨f.contDiff, f.hasCompactSupport⟩
  have hts : tsupport f ⊆ Ω := by
    rw [f.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by change s/2 < s; linarith)).trans hsΩ
  have hout : ∀ y ∉ Ω, f y = 0 ∧ El 1 f y = 0 ∧ pd 2 f y = 0 := by
    intro y hy
    have h0 : y ∉ tsupport f := fun h => hy (hts h)
    have h1 : ∀ j, tsupport (pd j f) ⊆ tsupport f := fun j => by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
      by_contra hcon
      apply hz
      have : f =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hcon
      unfold pd; rw [this.fderiv_eq]; simp
    have h2 : ∀ j, tsupport (pd j (pd j f)) ⊆ tsupport f := fun j => by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport f)
      by_contra hcon
      apply hz
      have : pd j f =ᶠ[𝓝 z] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hcon (h1 j h)
      unfold pd at this ⊢; rw [this.fderiv_eq]; simp
    refine ⟨image_eq_zero_of_notMem_tsupport h0, ?_,
      image_eq_zero_of_notMem_tsupport fun h => h0 (h1 2 h)⟩
    unfold El
    exact Finset.sum_eq_zero fun j _ => by
      rw [image_eq_zero_of_notMem_tsupport fun h => h0 (h2 j h), mul_zero]
  have key := theta_eq (A := A) (b := b) (e := e) ho hb hF hc hf
  have z1 : ∀ y, (TT c (chi Ω) y + quad A b e y) * El 1 f y = 0 := by
    intro y; by_cases hy : y ∈ Ω
    · rw [hK y hy, zero_mul]
    · rw [(hout y hy).2.1, mul_zero]
  have z2 : ∀ y, (conv (chi Ω) Pole.f y - (p ⬝ᵥ y + d)) * pd 2 f y = 0 := by
    intro y; by_cases hy : y ∈ Ω
    · rw [hF y hy, sub_self, zero_mul]
    · rw [(hout y hy).2.2, mul_zero]
  have z3 : ∫ y in Ω, f y = ∫ y, f y :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => (hout y hy).1
  simp only [z1, z2, integral_zero, mul_zero] at key
  rw [z3] at key
  have hpos : 0 < ∫ y, f y := f.integral_pos
  have : (p 2/c + 2*A.trace - 1) * ∫ y, f y = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hpos.ne'

include ho hb hF hK in
/-- **Lemma 4.2**: `ΔΘ ≥ 1 - χ_Ω` for `c < 0`. -/
theorem theta_sub (hc0 : c < 0) (hL : LipDom Ω) (hn : Ω.Nonempty) {φ : V → ℝ} (h : Test φ)
    (h0 : ∀ x, 0 ≤ φ x) :
    (∫ x, φ x) - ∫ x in Ω, φ x ≤ ∫ x, (TT c (chi Ω) x + quad A b e x) * El 1 φ x := by
  rw [theta_eq (A := A) (b := b) (e := e) ho hb hF hc0.ne h, theta_trace ho hb hF hc0.ne hK hn]
  have h1 := w_weak ho hb hF hL hn h h0
  have h2 : 0 ≤ -c⁻¹ := by rw [neg_nonneg]; exact (inv_neg''.mpr hc0).le
  have := mul_nonneg h2 h1
  linarith

end
end OpenRange
