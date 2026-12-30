import GapMain
import Aff

/-! From the weak equation of elastostatics to the potentials. -/

open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter Set Matrix
open GeminiEshelbyV4 (axisymStress vField)
open scoped Topology
noncomputable section
namespace WholeV4

def KelvinAffine (Ω : Set V) (l m a b : ℝ) : Prop :=
  ∃ ε : M, LeanSolid.LinearElasticity.stress l m ε = axisymStress a b ∧
    ∃ (MΩ : M) (mΩ : V), ∀ x ∈ Ω, kelvinRegionField Ω l m ε x = MΩ *ᵥ x + mΩ

theorem kelvin_grad {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    {u : J → V → ℝ} {G : Grad} (gu : WeakGrad u G)
    (eu : Balance (2*m*ν/(1-2*ν)) m G
      (load ho.measurableSet (finiteVol hb) (axisymStress a b)))
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    KelvinAffine Ω (2*m*ν/(1-2*ν)) m a b := by
  let l := 2*m*ν/(1-2*ν)
  have hp : 0 < 1-2*ν := by linarith
  have hm' : 0 < l+m := by
    rw [show l+m = m/(1-2*ν) by unfold l; field_simp; ring]
    positivity
  have hl : 0 < l+2*m := by linarith
  have hd : 0 < 3*l+2*m := by
    rw [show 3*l+2*m = 2*m*(1+ν)/(1-2*ν) by unfold l; field_simp; ring]
    have : 0 < 1+ν := by linarith
    positivity
  obtain ⟨ε,hε⟩ := compliance l m hm.ne' hd.ne' (axisymStress a b)
  rw [← hε] at eu
  have eq := compareGrad ho.measurableSet (finiteVol hb) l m ε hm.ne' hl.ne' gu eu
  refine ⟨ε, hε, GeminiEshelbyV4.kelvinRegionField_affine_of_weak_const_strain ho hb hconn hne l m ε hm.ne'
      hl.ne' A ?_⟩
  intro hf U i j
  rw [Sobolev.strain_apply,← eq i j,← eq j i]
  filter_upwards [hs i j, ae_restrict_of_ae (Lp.coeFn_smul (1/2 : ℝ) (G i j + G j i)),
    ae_restrict_of_ae (Lp.coeFn_add (G i j) (G j i))] with x hx hy hz
  rw [hy,Pi.smul_apply,hz]
  exact hx

theorem kelvin_weak {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    {u : J → V → ℝ} {G : Grad}
    (gu : ∀ i j (φ : T), Compact φ →
      (∫ x, φ x * G i j x) = -∫ x, u i x * (d j φ) x)
    (eu : ∀ i (φ : T), Compact φ → (∑ j, ∫ x, (d j φ) x *
      ((2*m*ν/(1-2*ν)) * (1 : M) i j * (∑ k, G k k x) +
        m * (G i j x + G j i x) - Ω.indicator (fun _ => axisymStress a b i j) x)) = 0)
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    KelvinAffine Ω (2*m*ν/(1-2*ν)) m a b := by
  have hg : WeakGrad u G := by
    intro i j φ hc
    rw [pair_eq]
    exact gu i j φ hc
  let l := 2*m*ν/(1-2*ν)
  let P := load ho.measurableSet (finiteVol hb) (axisymStress a b)
  have he : Balance l m G P := by
    intro i φ hφ
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (eu i φ hφ)
    rw [pair_eq]
    apply integral_congr_ae
    have ht : ∀ᵐ x ∂volume, tr G x = ∑ k, G k k x := by
      simp only [tr, Fin.sum_univ_three]
      filter_upwards [Lp.coeFn_add (G 0 0 + G 1 1) (G 2 2),
        Lp.coeFn_add (G 0 0) (G 1 1)] with x hx hy
      simp only [hx,Pi.add_apply,hy]
    filter_upwards [Lp.coeFn_sub (stress l m G i j) (P i j),
      Lp.coeFn_add ((l * (1 : M) i j) • tr G) (m • (G i j + G j i)),
      Lp.coeFn_smul (l * (1 : M) i j) (tr G),Lp.coeFn_smul m (G i j + G j i),
      Lp.coeFn_add (G i j) (G j i),ht,
      indicatorConstLp_coeFn (p := 2) (μ := volume) (hs := ho.measurableSet) (hμs := finiteVol hb) (c := axisymStress a b i j)]
      with x h0 h1 h2 h3 h4 h5 h6
    rw [h0,Pi.sub_apply,stress,h1,Pi.add_apply,h2,h3,Pi.smul_apply,Pi.smul_apply,h4,h5]
    unfold P load
    rw [h6]
    rfl
  exact kelvin_grad ho hb hconn hne ν m a b hn hn' hm hk hg he A hs


theorem fields_weak {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (hc : a*(1-2*ν)/(b-a) < 0)
    {u : J → V → ℝ} {G : Grad}
    (gu : ∀ i j (φ : T), Compact φ →
      (∫ x, φ x * G i j x) = -∫ x, u i x * (d j φ) x)
    (eu : ∀ i (φ : T), Compact φ → (∑ j, ∫ x, (d j φ) x *
      ((2*m*ν/(1-2*ν)) * (1 : M) i j * (∑ k, G k k x) +
        m * (G i j x + G j i x) - Ω.indicator (fun _ => axisymStress a b i j) x)) = 0)
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    ∃ (p : V) (d : ℝ) (A : M) (b' : V) (e : ℝ), Aᵀ = A ∧
      (∀ x ∈ Ω, Pole.conv (OpenRange.chi Ω) Pole.f x = p ⬝ᵥ x + d) ∧
      ∀ x ∈ Ω, OpenRange.TT (a*(1-2*ν)/(b-a)) (OpenRange.chi Ω) x + OpenRange.quad A b' e x = 0 := by
  obtain ⟨ε, hε, MΩ, mΩ, hΩ⟩ := kelvin_weak ho hb hconn hne ν m a b hn hn' hm hk gu eu A hs
  have hp : 0 < 1-2*ν := by linarith
  have h1ν : 1 - ν ≠ 0 := by linarith
  have hlm : 2*m*ν/(1-2*ν) + m = m/(1-2*ν) := by field_simp; ring
  have hlm' : 2*m*ν/(1-2*ν) + m ≠ 0 := by rw [hlm]; positivity
  have hl2 : 2*m*ν/(1-2*ν) + 2*m ≠ 0 := by
    have : 0 < m/(1-2*ν) := by positivity
    linarith
  have he : 2*m*ν/(1-2*ν)/(2*(2*m*ν/(1-2*ν)+m)) = ν := by
    rw [hlm]; field_simp
  have hC : -(b-a)/(2*m*(1-ν)) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (sub_ne_zero.mpr hk)) (mul_ne_zero (mul_ne_zero (by norm_num) hm.ne') h1ν)
  obtain ⟨p, d, A', b', e, hF, hT⟩ := OpenRange.fields_of_vField ho hb hconn hne hc h1ν hp.ne'
    ((-(b-a)/(2*m*(1-ν)))⁻¹ • MΩ) ((-(b-a)/(2*m*(1-ν)))⁻¹ • mΩ) (fun x hx => by
      ext j
      have h1 := GeminiEshelbyV4.kelvinRegionField_eq_vField ho.measurableSet hb _ m a b ε hε hm.ne' hlm' hl2 (sub_ne_zero.mpr hk) x j
      simp only [he] at h1
      rw [hΩ x hx] at h1
      change _ = -(b-a)/(2*m*(1-ν)) * vField ν _ (OpenRange.chi Ω) x j at h1
      rw [smul_mulVec, ← smul_add, Pi.smul_apply, h1, smul_eq_mul, inv_mul_cancel_left₀ hC])
  refine ⟨p, d, (1/2:ℝ) • (A' + A'ᵀ), b', e, ?_, hF, fun x hx => ?_⟩
  · rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  · rw [← hT x hx]; congr 1
    unfold OpenRange.quad
    have : x ⬝ᵥ (A'ᵀ *ᵥ x) = x ⬝ᵥ (A' *ᵥ x) := by
      rw [mulVec_transpose, dotProduct_comm, dotProduct_mulVec]
    rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, this, smul_eq_mul]; ring

end WholeV4
