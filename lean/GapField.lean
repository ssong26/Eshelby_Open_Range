import Rigidity
import GapCore

/-! The contact identity for every real `c`, from the weak equation, and the certificate of
    John for an arbitrary enclosing ellipsoid of least volume. The first proof is that of
    `eshelby_v4_rigidity_of_kelvin` (v1.0.2) up to the point where the range of `c` enters. -/

open MeasureTheory Filter Set Matrix
open LeanSolid.Elastostatics.Eshelby
open scoped Topology
noncomputable section
namespace GeminiEshelbyV4

theorem fieldData_of_kelvin {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (lam mu k₁ k₃ : ℝ) (ε : M)
    (hstress : LeanSolid.LinearElasticity.stress lam mu ε = axisymStress k₁ k₃)
    (hμ : mu ≠ 0) (hlm : lam + mu ≠ 0) (hLong : lam + 2 * mu ≠ 0)
    (hk : k₃ - k₁ ≠ 0)
    (hΩ_aff : ∃ (MΩ : M) (mΩ : V), ∀ x ∈ Ω, kelvinRegionField Ω lam mu ε x = MΩ *ᵥ x + mΩ)
    (hE_aff : ∀ (c0 : V) (H : M), H.PosDef →
      ∃ (ME : M) (mE : V), ∀ x ∈ JohnV4.openQuad c0 H,
        kelvinRegionField (JohnV4.openQuad c0 H) lam mu ε x = ME *ᵥ x + mE) :
    ∀ D : JohnV4.Certificate Ω, JohnV4.FieldData D
      (k₁ * (1 - 2 * (lam / (2 * (lam + mu)))) / (k₃ - k₁)) := by
  let ν := lam / (2 * (lam + mu))
  have h1ν : 1 - ν ≠ 0 := by
    have he : 1 - ν = (lam + 2 * mu) / (2 * (lam + mu)) := by
      dsimp only [ν]; field_simp; ring
    rw [he]
    exact div_ne_zero hLong (mul_ne_zero (by norm_num) hlm)
  have h12ν : 1 - 2 * ν ≠ 0 := by
    have he : 1 - 2 * ν = mu / (lam + mu) := by
      dsimp only [ν]; field_simp; ring
    rw [he]
    exact div_ne_zero hμ hlm
  let Cstar := -(k₃ - k₁) / (2 * mu * (1 - ν))
  have hCstar : Cstar ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hk) (mul_ne_zero (mul_ne_zero (by norm_num) hμ) h1ν)
  intro D
  obtain ⟨MΩ, mΩ, hΩ⟩ := hΩ_aff
  obtain ⟨ME, mE, hE⟩ := hE_aff D.c D.H D.pd
  have hE_open : IsOpen (JohnV4.openQuad D.c D.H) := JohnV4.openQ D.c D.H
  have hE_bdd : Bornology.IsBounded (JohnV4.openQuad D.c D.H) := by
    have hcomp : IsCompact (JohnV4.closedQuad D.c D.H) := by
      have heq : JohnV4.closedQuad D.c D.H = (fun z => z + D.c) '' JohnV4.closedQuad 0 D.H := by
        ext x
        simp only [JohnV4.closedQuad, sub_zero, mem_ofPred_eq, mem_image]
        constructor
        · intro hx; exact ⟨x - D.c, hx, sub_add_cancel x D.c⟩
        · rintro ⟨z, hz, rfl⟩; simpa using hz
      rw [heq]
      have h0 : IsCompact (JohnV4.closedQuad 0 D.H) := by
        open scoped MatrixOrder in
        obtain ⟨A, hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp D.pd.posSemidef.nonneg
        have hEq : D.H = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using hA
        have hdet : A.det ≠ 0 := by
          intro h0
          have hp := D.pd.det_pos
          rw [hEq, det_mul, h0, mul_zero] at hp
          exact lt_irrefl _ hp
        have hu' := isUnit_iff_ne_zero.mpr hdet
        have himg : JohnV4.closedQuad 0 D.H =
            (fun z => A⁻¹ *ᵥ z) '' {z : V | JohnV4.normSq z ≤ 1} := by
          ext x
          simp only [JohnV4.closedQuad, sub_zero, mem_ofPred_eq, mem_image, hEq, JohnV4.gram]
          constructor
          · intro hx
            exact ⟨A *ᵥ x, hx, by rw [mulVec_mulVec, nonsing_inv_mul A hu', one_mulVec]⟩
          · rintro ⟨z, hz, rfl⟩
            rwa [mulVec_mulVec, mul_nonsing_inv A hu', one_mulVec]
        rw [himg]
        have hballC : IsCompact {z : V | JohnV4.normSq z ≤ 1} :=
          (isCompact_Icc (a := (-1 : V)) (b := 1)).of_isClosed_subset
            (isClosed_le JohnV4.contSq continuous_const) (fun z hz => JohnV4.coordBound z hz)
        exact hballC.image (JohnV4.mvCont A⁻¹)
      exact h0.image (continuous_id.add continuous_const)
    exact hcomp.isBounded.subset fun x hx => (show (x - D.c) ⬝ᵥ (D.H *ᵥ (x - D.c)) < 1 from hx).le
  have hshift_ell : JohnV4.shift (JohnV4.openQuad D.c D.H) D.c = V4.ell D.H := by
    ext x
    simp [JohnV4.shift, JohnV4.openQuad, V4.ell]
  have hshift_sub : JohnV4.shift Ω D.c ⊆ V4.ell D.H := fun x hx => D.inside x hx
  have hshift_Ω_open : IsOpen (JohnV4.shift Ω D.c) := ho.preimage (continuous_id.add continuous_const)
  have hshift_Ω_bdd : Bornology.IsBounded (JohnV4.shift Ω D.c) := by
    have heq : JohnV4.shift Ω D.c = (fun x => x - D.c) '' Ω := by
      ext x
      simp only [JohnV4.shift, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x + D.c, hx, add_sub_cancel_right x D.c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact (hb.isCompact_closure.image (continuous_id.sub continuous_const)).isBounded.subset
      (Set.image_mono subset_closure)
  have hell_bdd : Bornology.IsBounded (V4.ell D.H) := by
    rw [← hshift_ell]
    have heq : JohnV4.shift (JohnV4.openQuad D.c D.H) D.c =
        (fun x => x - D.c) '' JohnV4.openQuad D.c D.H := by
      ext x
      simp only [JohnV4.shift, mem_ofPred_eq, mem_image]
      constructor
      · intro hx; exact ⟨x + D.c, hx, add_sub_cancel_right x D.c⟩
      · rintro ⟨y, hy, rfl⟩; simpa using hy
    rw [heq]
    exact (hE_bdd.isCompact_closure.image (continuous_id.sub continuous_const)).isBounded.subset
      (Set.image_mono subset_closure)
  let M0 : M := Cstar⁻¹ • (ME - MΩ)
  let m0 : V := Cstar⁻¹ • ((ME - MΩ) *ᵥ D.c + (mE - mΩ))
  let c := k₁ * (1 - 2 * ν) / (k₃ - k₁)
  refine fieldData_of_vField_affine ho hconn hne D ν c h1ν h12ν M0 m0 fun x hx => ?_
  funext j
  have hdiff := vField_sdiff hshift_Ω_open.measurableSet hshift_Ω_bdd
    (V4.openEll D.H).measurableSet hell_bdd hshift_sub ν c x j
  rw [hdiff]
  have hshift_v (s : Set V) :
      vField ν c ((JohnV4.shift s D.c).indicator (1 : V → ℝ)) x j =
        vField ν c (s.indicator (1 : V → ℝ)) (x + D.c) j := by
    unfold vField BField
    rw [conv_indicator_shift s (Pole.b _ j) D.c x,
      conv_indicator_shift s Pole.f D.c x]
  rw [← hshift_ell, hshift_v (JohnV4.openQuad D.c D.H), hshift_v Ω]
  have hKE := kelvinRegionField_eq_vField hE_open.measurableSet hE_bdd lam mu k₁ k₃ ε hstress
    hμ hlm hLong hk (x + D.c) j
  have hKΩ := kelvinRegionField_eq_vField ho.measurableSet hb lam mu k₁ k₃ ε hstress
    hμ hlm hLong hk (x + D.c) j
  dsimp only at hKE hKΩ
  change kelvinRegionField (JohnV4.openQuad D.c D.H) lam mu ε (x + D.c) j =
    Cstar * vField ν c ((JohnV4.openQuad D.c D.H).indicator 1) (x + D.c) j at hKE
  change kelvinRegionField Ω lam mu ε (x + D.c) j =
    Cstar * vField ν c (Ω.indicator 1) (x + D.c) j at hKΩ
  have hxΩ : x + D.c ∈ Ω := hx
  have hxE : x + D.c ∈ JohnV4.openQuad D.c D.H := D.sub hxΩ
  have h1 := congrFun (hE (x + D.c) hxE) j
  have h2 := congrFun (hΩ (x + D.c) hxΩ) j
  rw [h1] at hKE
  rw [h2] at hKΩ
  have hsub_val :
      Cstar * (vField ν c ((JohnV4.openQuad D.c D.H).indicator 1) (x + D.c) j -
        vField ν c (Ω.indicator 1) (x + D.c) j) =
      (ME *ᵥ (x + D.c) + mE) j - (MΩ *ᵥ (x + D.c) + mΩ) j := by
    rw [mul_sub, ← hKE, ← hKΩ]
  have hrhs_val :
      ((ME *ᵥ (x + D.c) + mE) j - (MΩ *ᵥ (x + D.c) + mΩ) j) =
        Cstar * (M0 *ᵥ x + m0) j := by
    dsimp only [M0, m0]
    rw [smul_mulVec, sub_mulVec, sub_mulVec, mulVec_add, mulVec_add]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hCstar]
    ring
  rw [hrhs_val] at hsub_val
  exact mul_left_cancel₀ hCstar hsub_val

end GeminiEshelbyV4

namespace OpenRange
open JohnV4

/-- `closedQuad c H` is an enclosing ellipsoid of `Ω` of least volume. -/
def Enclosing (Ω : Set V) (c : V) (H : M) : Prop :=
  H.PosDef ∧ closure Ω ⊆ closedQuad c H ∧
    ∀ (d : V) (P : M), P.PosDef → closure Ω ⊆ closedQuad d P →
      volume (closedQuad c H) ≤ volume (closedQuad d P)

set_option maxHeartbeats 900000 in
theorem johnOf {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {A : M} {b : V} (h : Best (closure Ω) A b) :
    ∃ D : Certificate Ω, D.H = Aᵀ * A ∧ D.c = -(A⁻¹ *ᵥ b) := by
  have hk := hb.isCompact_closure
  have hsub : Ω ⊆ interior (closure Ω) := interior_maximal subset_closure ho
  have ha := abs_pos.mp h.2.1
  have hu := isUnit_iff_ne_zero.mpr ha
  let c := -(A⁻¹ *ᵥ b)
  have hc : A *ᵥ c + b = 0 := by
    unfold c
    rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec, neg_add_cancel]
  have he := quadEq A b c hc
  have hs : closure Ω ⊆ body A b := fun _ hx => h.1 _ hx
  have hi (x : V) (hx : x ∈ Ω) : normSq (aff A b x) < 1 := by
    refine lt_of_le_of_ne (h.1 x (subset_closure hx)) ?_
    exact fun eq => strictInterior A b x eq c hc (interior_mono hs (hsub hx))
  let Y := aff A b '' closure Ω
  have hy : IsCompact Y := hk.image ((mvCont A).add continuous_const)
  have hball : ∀ x ∈ Y, normSq x ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    exact h.1 x hx
  obtain ⟨I,fi,ne,z,w,hz,hw,ht,h0,h2⟩ := rawData hy hball (normalized h)
  let p := fun i => A⁻¹ *ᵥ z i
  have hq (i : I) : A *ᵥ p i = z i := by
    unfold p
    rw [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
  have hg : (A⁻¹ * (A⁻¹)ᵀ).PosDef := by
    simpa using gramPD (A⁻¹)ᵀ (by rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero ha)
  obtain ⟨hf,hd⟩ := transform A⁻¹ z w h0 h2
  refine ⟨⟨c,Aᵀ*A,A⁻¹*(A⁻¹)ᵀ,gramPD A ha,hg,shape A hu,he.symm ▸ hs,?_,?_,
    I,fi,ne,p,w,hw,?_,?_,ht,hf,hd⟩,rfl,rfl⟩
  · intro C d hn hh
    rw [he]
    exact minimum h C d hn hh
  · intro x hx
    have hx' := hi (x+c) hx
    rwa [aff, mulVec_add, add_assoc, hc, add_zero, ← JohnV4.gram] at hx'
  · intro i
    obtain ⟨x,hx,eq⟩ := (hz i).1
    have hi' : p i + c = x := by
      change A⁻¹ *ᵥ z i + -(A⁻¹ *ᵥ b) = x
      rw [← eq, invImage A hu]
    rw [hi', frontier, ho.interior_eq]
    exact ⟨hx, fun hh => (hi x hh).ne (eq.symm ▸ (hz i).2)⟩
  · intro i
    rw [JohnV4.gram,hq]
    exact (hz i).2

theorem unitBall_vol : volume {x : V | normSq x ≤ 1} ≠ 0 ∧ volume {x : V | normSq x ≤ 1} ≠ ⊤ := by
  constructor
  · have ho : IsOpen {x : V | normSq x < 1} := isOpen_lt contSq continuous_const
    have h := ho.measure_pos (volume : Measure V) ⟨0, by simp [normSq]⟩
    exact (h.trans_le (measure_mono fun x (hx : normSq x < 1) => hx.le)).ne'
  · have : IsCompact {z : V | normSq z ≤ 1} :=
      (isCompact_Icc (a := (-1 : V)) (b := 1)).of_isClosed_subset
        (isClosed_le contSq continuous_const) (fun z hz => coordBound z hz)
    exact this.measure_lt_top.ne

open scoped MatrixOrder in
/-- Every enclosing ellipsoid of least volume has a certificate. -/
theorem certificate {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c : V} {H : M} (h : Enclosing Ω c H) :
    ∃ D : Certificate Ω, D.H = H ∧ D.c = c := by
  obtain ⟨hp, hc, hm⟩ := h
  obtain ⟨A,he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  have eq : H = Aᵀ * A := by simpa [Matrix.star_eq_conjTranspose] using he
  have ha : A.det ≠ 0 := by
    intro hn
    have hz := hp.det_pos
    rw [eq,det_mul,hn,mul_zero] at hz
    exact lt_irrefl _ hz
  have hu := isUnit_iff_ne_zero.mpr ha
  have ht : closedQuad c H = body A (-(A *ᵥ c)) := by
    rw [eq]; exact quadEq A _ _ (add_neg_cancel _)
  have hbest : Best (closure Ω) A (-(A *ᵥ c)) := by
    refine ⟨fun x hx => ?_, abs_pos.mpr ha, fun C d hC => ?_⟩
    · have := hc hx
      rw [ht] at this
      exact this
    · by_cases hd : C.det = 0
      · rw [hd, abs_zero]; exact abs_nonneg _
      have hCu := isUnit_iff_ne_zero.mpr hd
      have h0 : C *ᵥ (-(C⁻¹ *ᵥ d)) + d = 0 := by
        rw [mulVec_neg, mulVec_mulVec, mul_nonsing_inv C hCu, one_mulVec, neg_add_cancel]
      have hq := quadEq C d _ h0
      have := hm _ _ (gramPD C hd) (by rw [hq]; exact fun x hx => hC x hx)
      rw [hq, ht, bodyVol A _ ha, bodyVol C d hd, abs_inv, abs_inv] at this
      have h1 := (ENNReal.mul_le_mul_iff_left unitBall_vol.1 unitBall_vol.2).mp this
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      exact (inv_le_inv₀ (abs_pos.mpr ha) (abs_pos.mpr hd)).mp h2
  obtain ⟨D, h1, h2⟩ := johnOf ho hb hbest
  refine ⟨D, h1.trans eq.symm, h2.trans ?_⟩
  rw [mulVec_neg, neg_neg, mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]

/-- The enclosing ellipsoid exists. -/
theorem exists_enclosing {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : ∃ c H, Enclosing Ω c H := by
  obtain ⟨D⟩ := john ho hb hne
  exact ⟨D.c, D.H, D.pd, D.cover, fun d P hP hs => D.minimal d P hP hs⟩

attribute [local instance] Certificate.fi Certificate.ne

/-- The contact identity (T) for every real `c`. -/
theorem identity {Ω : Set V} (D : Certificate Ω) {c : ℝ} (hF : FieldData D c) :
    (∀ i, IntegrableOn (V4.kernel D.H c (D.p i)) (V4.ell D.H \ shift Ω D.c)) ∧
      ∑ i, D.w i * ∫ y in V4.ell D.H \ shift Ω D.c, V4.kernel D.H c (D.p i) y = 0 := by
  obtain ⟨B,A,a,hB,ha,ht,hint,hk⟩ := hF
  refine ⟨hint, ?_⟩
  have hcl : ∀ x ∈ closure (shift Ω D.c), B x = A *ᵥ x + a := by
    intro x hx
    have hcont : Continuous fun x : V => A *ᵥ x + a := (mvCont A).add continuous_const
    exact closure_minimal (fun x hx => ha x hx) (isClosed_eq hB hcont) hx
  have h := D.trace A a
  rw [ht, zero_div] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← hk i, hcl _ (D.pclosure i)]
  rfl

end OpenRange
