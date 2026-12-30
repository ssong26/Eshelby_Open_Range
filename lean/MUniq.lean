import MExist

/-! Lemma 5.1: the matched ellipsoid exists and is unique. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem matched_of {c : ℝ} (hc : c < 0) {A : Mat} (hA : Aᵀ = A) {b x0 : V} (hAx : A *ᵥ x0 = -(1/2:ℝ) • b) {e : ℝ} {G : Mat} (hG : G.PosDef)
    {θ l : ℝ} (hθ : 0 < θ) (hl : 0 < l) (hAP : A = θ • PP (-1/(2*c)) G) (hM : θ*(l*tau (-1/(2*c)) G) = x0 ⬝ᵥ (A *ᵥ x0) - e) :
    Matched c (quad A b e) x0 (l • G) θ := by
  have hδ : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  refine ⟨hG.smul hl, hθ, fun x hx => ?_⟩
  have hx' : (x - x0) ⬝ᵥ ((l • G)⁻¹ *ᵥ (x - x0)) < 1 := hx
  have e1 : (x-x0) ⬝ᵥ (A *ᵥ (x-x0)) = θ*((x-x0) ⬝ᵥ (PP (-1/(2*c)) G *ᵥ (x-x0))) := by
    calc _ = (x-x0) ⬝ᵥ ((θ • PP (-1/(2*c)) G) *ᵥ (x-x0)) := by rw [← hAP]
      _ = _ := by rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have e3 : TT c (chi (Ell x0 (l • G))) x = l*tau (-1/(2*c)) G - (x-x0) ⬝ᵥ (PP (-1/(2*c)) G *ᵥ (x-x0)) := by
    rw [TT_shift, TT_kap hc.ne, EG_in hδ (hG.smul hl) hx'.le, tau_smul hl, PP_smul hl]
  rw [e3, quad_centre hA hAx e x, e1, mul_sub, hM]; ring

/-- **Lemma 5.1, existence.** -/
theorem matched_exists {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty)
    {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ} (hA : Aᵀ = A) (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) :
    ∃ (x0 : V) (G : Mat) (θ : ℝ), Matched c (quad A b e) x0 G θ := by
  have hδ : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  have hp := Real.pi_pos
  have hAp := posA ho hb hL hn hc hA hK
  obtain ⟨G, hG, hsh⟩ := shape hδ hAp
  generalize hδd : -1/(2*c) = δ at hδ hsh
  have hd : 0 < Real.sqrt G.det := Real.sqrt_pos.mpr hG.det_pos
  let θ := 2*Real.pi/Real.sqrt G.det
  have hθ : 0 < θ := by positivity
  have hAP : A = θ • PP δ G := by
    refine sym_ext hA (by rw [transpose_smul, PP_symm]) fun x => ?_
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, PP_dot hδ hG, hsh x]
    simp only [θ]; field_simp; ring
  let x0 : V := A⁻¹ *ᵥ (-(1/2:ℝ) • b)
  have hAx : A *ᵥ x0 = -(1/2:ℝ) • b := by
    simp only [x0]; rw [mulVec_mulVec, mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hAp.det_pos.ne'), one_mulVec]
  let M := x0 ⬝ᵥ (A *ᵥ x0) - e
  have hM : 0 < M := by
    obtain ⟨x, hx⟩ := hn
    have h1 := hK x hx
    rw [quad_centre hA hAx e x] at h1
    have h2 := TT_pos ho hb ⟨x, hx⟩ hc x
    have h3 : 0 ≤ (x-x0) ⬝ᵥ (A *ᵥ (x-x0)) := by simpa using hAp.posSemidef.dotProduct_mulVec_nonneg (x-x0)
    simp only [M]; linarith
  have hτ : 0 < tau δ G := by
    have h1 := EG_in hδ hG (x := 0) (by simp)
    rw [zero_dotProduct, sub_zero] at h1
    rw [← h1]
    have h2 := TT_pos (EG_open G) (EG_bdd hG) ⟨0, by change (0:V) ⬝ᵥ _ < 1; simp⟩ hc 0
    rwa [TT_kap hc.ne, hδd] at h2
  let l := M/(θ*tau δ G)
  have hl : 0 < l := by positivity
  refine ⟨x0, l • G, θ, matched_of hc hA hAx hG hθ hl (by rw [hδd]; exact hAP) ?_⟩
  rw [hδd]; simp only [l]; field_simp; rfl

/-- **Lemma 5.1, uniqueness.** -/
theorem matched_unique {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ} {x0 x1 : V} {G G1 : Mat} {θ θ1 : ℝ}
    (h : Matched c (quad A b e) x0 G θ) (h1 : Matched c (quad A b e) x1 G1 θ1) :
    Ell x0 G = Ell x1 G1 ∧ θ = θ1 := by
  obtain ⟨hG, hθ, hE⟩ := h
  have qs : ∀ x, quad (θ⁻¹ • A) (θ⁻¹ • b) (θ⁻¹*e) x = θ⁻¹ * quad A b e x := fun x => by
    unfold quad; simp only [smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul]; ring
  have hb : Bornology.IsBounded (Ell x0 G) := by
    have h2 := res_bdd (-x0) one_pos (EG_bdd hG)
    refine h2.subset fun x hx => ?_
    change -x0 + (1:ℝ) • x ∈ EG G
    rw [one_smul, neg_add_eq_sub]; exact hx
  have hset : Ell x0 G = Ell x1 G1 := by
    refine energy_eq' (JohnV4.openQ _ _) hb (Ell_interior hG) hc (A := θ⁻¹ • A) (b := θ⁻¹ • b) (e := θ⁻¹*e) (θ := θ⁻¹*θ1)
      (fun x hx => ?_) ⟨h1.1, mul_pos (inv_pos.mpr hθ) h1.2.1, fun x hx => ?_⟩ (integral_nonneg fun x => ?_)
    · rw [qs]; have := hE x hx
      change TT c (chi (Ell x0 G)) x + θ⁻¹ * quad A b e x = 0
      calc _ = θ⁻¹*(θ * TT c (chi (Ell x0 G)) x + quad A b e x) := by field_simp
        _ = 0 := by rw [this, mul_zero]
    · rw [qs, mul_assoc, ← mul_add, h1.2.2 x hx, mul_zero]
    · have := Matched.nonneg hc ⟨hG, hθ, hE⟩ x
      change 0 ≤ TT c (chi (Ell x0 G)) x + quad (θ⁻¹ • A) (θ⁻¹ • b) (θ⁻¹*e) x
      rw [qs]
      have e : TT c (chi (Ell x0 G)) x + θ⁻¹ * quad A b e x = θ⁻¹*(θ * TT c (chi (Ell x0 G)) x + quad A b e x) := by field_simp
      rw [e]; positivity
  refine ⟨hset, ?_⟩
  have a1 := hE x0 (Ell_ne x0 G)
  have a2 := h1.2.2 x0 (hset ▸ Ell_ne x0 G)
  rw [← hset] at a2
  have a3 := TT_pos (JohnV4.openQ x0 G⁻¹) hb ⟨x0, Ell_ne x0 G⟩ hc x0
  change 0 < TT c (chi (Ell x0 G)) x0 at a3
  have : (θ - θ1)*TT c (chi (Ell x0 G)) x0 = 0 := by linarith
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h a3.ne'

end OpenRange
