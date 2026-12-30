import MUniq
import Past

/-! Lemma 5.1 and Theorem 1.4, from the weak equation. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem quad_seg (A : Mat) (b : V) (e : ℝ) (x v : V) (t : ℝ) :
    quad A b e (x + t • v) = t^2*(v ⬝ᵥ (A *ᵥ v)) + t*(v ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ v) + b ⬝ᵥ v) + quad A b e x := by
  unfold quad
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- a quadratic polynomial is determined by its values on a nonempty open set -/
theorem quad_unique {Ω : Set V} (ho : IsOpen Ω) (hn : Ω.Nonempty) {A A' : Mat} {b b' : V} {e e' : ℝ}
    (h : ∀ x ∈ Ω, quad A b e x = quad A' b' e' x) : quad A b e = quad A' b' e' := by
  obtain ⟨x, hx⟩ := hn
  funext y
  set v := y - x
  have hy : y = x + (1:ℝ) • v := by simp [v]
  have hc : Continuous fun t : ℝ => x + t • v := by fun_prop
  have hU : IsOpen ((fun t : ℝ => x + t • v) ⁻¹' Ω) := ho.preimage hc
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hU 0 (by simpa using hx)
  have k : ∀ t : ℝ, |t| < r → quad A b e (x + t • v) = quad A' b' e' (x + t • v) := fun t ht =>
    h _ (hB (by simpa [Metric.mem_ball, Real.dist_eq] using ht))
  have k0 := h x hx
  have k1 := k (r/2) (by rw [abs_of_pos (by positivity)]; linarith)
  have k2 := k (-(r/2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith)
  rw [quad_seg, quad_seg, k0] at k1 k2
  rw [hy, quad_seg, quad_seg, k0]
  set p := v ⬝ᵥ (A *ᵥ v)
  set p' := v ⬝ᵥ (A' *ᵥ v)
  set s := v ⬝ᵥ (A *ᵥ x) + x ⬝ᵥ (A *ᵥ v) + b ⬝ᵥ v
  set s' := v ⬝ᵥ (A' *ᵥ x) + x ⬝ᵥ (A' *ᵥ v) + b' ⬝ᵥ v
  have e1 : (r/2)^2*(p-p') = 0 := by linarith
  have e2 : (r/2)*(s-s') = 0 := by linarith
  have e3 : p - p' = 0 := (mul_eq_zero.mp e1).resolve_left (by positivity)
  have e4 : s - s' = 0 := (mul_eq_zero.mp e2).resolve_left (by positivity)
  linarith

/-- `E` (an open ellipsoid) with the density `θ > 0` is matched to `Ω`: there is a quadratic polynomial `q` with
    `T χ_Ω + q = 0` in `Ω` and `T (θ χ_E) + q = 0` in `E`. -/
def IsMatched (Ω : Set V) (c : ℝ) (E : Set V) (θ : ℝ) : Prop :=
  ∃ (A : Mat) (b : V) (e : ℝ), Aᵀ = A ∧ (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) ∧
    (∃ (x0 : V) (H : Mat), H.PosDef ∧ E = JohnV4.openQuad x0 H) ∧ 0 < θ ∧
    ∀ x ∈ E, θ * TT c (chi E) x + quad A b e x = 0

theorem IsMatched.matched {Ω E : Set V} {c θ : ℝ} (ho : IsOpen Ω) (hn : Ω.Nonempty) (h : IsMatched Ω c E θ)
    {A : Mat} {b : V} {e : ℝ} (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0)
    {x0 : V} {G : Mat} (hG : G.PosDef) (hE : E = Ell x0 G) : Matched c (quad A b e) x0 G θ := by
  obtain ⟨A', b', e', -, hK', -, hθ, hE'⟩ := h
  have := quad_unique ho hn (A := A) (b := b) (e := e) (A' := A') (b' := b') (e' := e')
    fun x hx => by linarith [hK x hx, hK' x hx]
  subst hE
  exact ⟨hG, hθ, fun x hx => by rw [this]; exact hE' x hx⟩

theorem ell_repr {E : Set V} (h : ∃ (x0 : V) (H : Mat), H.PosDef ∧ E = JohnV4.openQuad x0 H) :
    ∃ (x0 : V) (G : Mat), G.PosDef ∧ E = Ell x0 G := by
  obtain ⟨x0, H, hH, rfl⟩ := h
  exact ⟨x0, H⁻¹, hH.inv, by unfold Ell; rw [nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]⟩

end OpenRange

namespace WholeV4
open OpenRange (LipDom IsMatched TT chi quad Ell focal)

/-- **Lemma 5.1.** For `c < 0` there are a unique ellipsoid `E` and a unique `θ > 0` matched to `Ω`. -/
theorem matched_ellipsoid (Ω : Set V) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hL : LipDom Ω) (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (hc : a*(1-2*ν)/(b-a) < 0) (hU : UniformStrain Ω ν m a b) :
    ∃! p : Set V × ℝ, IsMatched Ω (a*(1-2*ν)/(b-a)) p.1 p.2 := by
  obtain ⟨u, G, A, gu, eu, hs⟩ := hU
  obtain ⟨p, d, A, b', e, hA, -, hK⟩ := fields_weak ho hb hconn hne ν m a b hn hn' hm hk hc gu eu A hs
  obtain ⟨x0, G, θ, h⟩ := OpenRange.matched_exists ho hb hL hne hc hA hK
  refine ⟨(Ell x0 G, θ), ⟨A, b', e, hA, hK, ⟨x0, G⁻¹, h.1.inv, rfl⟩, h.2.1, h.2.2⟩, ?_⟩
  rintro ⟨E, θ1⟩ h1
  obtain ⟨x1, G1, hG1, hE1⟩ := OpenRange.ell_repr h1.choose_spec.choose_spec.choose_spec.2.2.1
  obtain ⟨r1, r2⟩ := OpenRange.matched_unique hc h (h1.matched ho hne hK hG1 hE1)
  simp only at hE1 r2
  rw [hE1, ← r1, ← r2]

/-- **Theorem 1.4 (focal criterion).** If the closure of `Ω` contains the focal set of its matched ellipsoid `E`,
    then `Ω = E`. Here `E = {x | (x-x₀)·G⁻¹(x-x₀) < 1}`. -/
theorem focal_criterion (Ω : Set V) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hconn : IsPreconnected Ω)
    (hne : Ω.Nonempty) (hL : LipDom Ω) (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (hc : a*(1-2*ν)/(b-a) < 0) (hU : UniformStrain Ω ν m a b)
    (x₀ : V) (G : M) (hG : G.PosDef) (θ : ℝ) (hE : IsMatched Ω (a*(1-2*ν)/(b-a)) (Ell x₀ G) θ)
    (hf : focal x₀ G ⊆ closure Ω) : Ω = Ell x₀ G := by
  obtain ⟨u, G', A, gu, eu, hs⟩ := hU
  obtain ⟨p, d, A, b', e, hA, hF, hK⟩ := fields_weak ho hb hconn hne ν m a b hn hn' hm hk hc gu eu A hs
  exact OpenRange.focal_pot ho hb hL hne hc hF hK (hE.matched ho hne hK hG rfl) hf

end WholeV4
