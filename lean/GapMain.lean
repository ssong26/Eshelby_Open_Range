import GapFinal

/-! Theorem 1.1 of the open-range paper, from the weak equation of elastostatics. -/

open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter Set
open GeminiEshelbyV4 (axisymStress)
open scoped Topology
noncomputable section
namespace WholeV4

theorem fieldData_grad {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    {u : J → V → ℝ} {G : Grad} (gu : WeakGrad u G)
    (eu : Balance (2*m*ν/(1-2*ν)) m G
      (load ho.measurableSet (finiteVol hb) (axisymStress a b)))
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j) :
    ∀ D : JohnV4.Certificate Ω, JohnV4.FieldData D (a*(1-2*ν)/(b-a)) := by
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
  have he : l/(2*(l+m)) = ν := by
    rw [div_eq_iff (by positivity)]
    unfold l
    field_simp
    ring
  obtain ⟨ε,hε⟩ := compliance l m hm.ne' hd.ne' (axisymStress a b)
  rw [← hε] at eu
  have eq := compareGrad ho.measurableSet (finiteVol hb) l m ε hm.ne' hl.ne' gu eu
  have key := GeminiEshelbyV4.fieldData_of_kelvin ho hb hconn hne l m a b ε hε hm.ne'
    hm'.ne' hl.ne' (sub_ne_zero.mpr hk)
    (GeminiEshelbyV4.kelvinRegionField_affine_of_weak_const_strain ho hb hconn hne l m ε hm.ne'
      hl.ne' A ?_)
    (fun c0 H hp => GeminiEshelbyV4.kelvinRegionField_openQuad_affine c0 H hp l m ε hm.ne' hl.ne')
  · rwa [he] at key
  intro hf U i j
  rw [Sobolev.strain_apply,← eq i j,← eq j i]
  filter_upwards [hs i j, ae_restrict_of_ae (Lp.coeFn_smul (1/2 : ℝ) (G i j + G j i)),
    ae_restrict_of_ae (Lp.coeFn_add (G i j) (G j i))] with x hx hy hz
  rw [hy,Pi.smul_apply,hz]
  exact hx

theorem fieldData_weak {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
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
    ∀ D : JohnV4.Certificate Ω, JohnV4.FieldData D (a*(1-2*ν)/(b-a)) := by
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
  exact fieldData_grad ho hb hconn hne ν m a b hn hn' hm hk hg he A hs

/-- **Theorem 1.1 (gap estimate).** `Ω` is a nonempty bounded connected open set, the solid is
    isotropic with shear modulus `m > 0` and Poisson ratio `ν ∈ (-1, 1/2)`, the eigenstress is
    `diag (a, a, b)` with `a ≠ b`, `G` is the square integrable weak gradient of a displacement
    `u` that solves the weak equation in the whole space, and the strain is a.e. constant in
    `Ω`. `closedQuad c₀ H` is any ellipsoid of least volume containing the closure of `Ω`.
    With `c = a(1-2ν)/(b-a) ∈ (-1, 1/2)` and `Λ = diam Ω / |Ω|^{1/3}`, both bounds hold.
    No symmetry and no regularity of the boundary is assumed; `a = 0` is allowed. -/
theorem gap_estimate {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hconn : IsPreconnected Ω) (hne : Ω.Nonempty)
    (ν m a b : ℝ) (hn : -1 < ν) (hn' : ν < 1/2) (hm : 0 < m) (hk : b ≠ a)
    (h1 : -1 < a*(1-2*ν)/(b-a)) (h2 : a*(1-2*ν)/(b-a) < 1/2)
    {u : J → V → ℝ} {G : Grad}
    (gu : ∀ i j (φ : T), Compact φ →
      (∫ x, φ x * G i j x) = -∫ x, u i x * (d j φ) x)
    (eu : ∀ i (φ : T), Compact φ → (∑ j, ∫ x, (d j φ) x *
      ((2*m*ν/(1-2*ν)) * (1 : M) i j * (∑ k, G k k x) +
        m * (G i j x + G j i x) - Ω.indicator (fun _ => axisymStress a b i j) x)) = 0)
    (A : M) (hs : ∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω]
      fun _ => A i j)
    {c₀ : V} {H : M} (hE : OpenRange.Enclosing Ω c₀ H) :
    volume.real (JohnV4.openQuad c₀ H \ Ω) / volume.real Ω ≤
      8*Real.pi/3*(648*Real.pi^2)^(3/2 : ℝ) * OpenRange.Lam Ω^12 *
        (2/3*(1+a*(1-2*ν)/(b-a)))^(5/2 : ℝ) ∧
    volume.real (JohnV4.openQuad c₀ H \ Ω) / volume.real Ω ≤
      4*Real.sqrt 2*Real.pi/3*(648*Real.sqrt 3*Real.pi^3)^(3/2 : ℝ) *
        OpenRange.Lam Ω^(33/2 : ℝ) * (2/3*(1/2-a*(1-2*ν)/(b-a)))^2 := by
  obtain ⟨D, rfl, rfl⟩ := OpenRange.certificate ho hb hE
  exact OpenRange.gapD ho hb hne D
    (fieldData_weak ho hb hconn hne ν m a b hn hn' hm hk gu eu A hs D) h1 h2

/-- The enclosing ellipsoid in `gap_estimate` exists, so that theorem is not empty. -/
theorem enclosing_exists {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) : ∃ c₀ H, OpenRange.Enclosing Ω c₀ H :=
  OpenRange.exists_enclosing ho hb hne

#print axioms gap_estimate
#print axioms enclosing_exists
end WholeV4
