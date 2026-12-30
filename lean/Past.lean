import Iso

/-! Theorems 1.2 and 1.3 from the weak equation of elastostatics. -/

open LeanSolid.Elastostatics LeanSolid.Elastostatics.Eshelby
open MeasureTheory Filter Set Matrix
open GeminiEshelbyV4 (axisymStress)
open scoped Topology
noncomputable section
namespace WholeV4
open OpenRange (Lam LipDom)
open JohnV4 (openQuad)

/-- `Ω` has uniform strain for the eigenstress `diag (a, a, b)` in the isotropic solid with shear
    modulus `m` and Poisson ratio `ν`: some displacement `u` with square integrable weak gradient `G`
    solves the weak equation in the whole space, and its strain is a.e. constant in `Ω`. -/
def UniformStrain (Ω : Set V) (ν m a b : ℝ) : Prop :=
  ∃ (u : J → V → ℝ) (G : Grad) (A : M),
    (∀ i j (φ : T), Compact φ → (∫ x, φ x * G i j x) = -∫ x, u i x * (d j φ) x) ∧
    (∀ i (φ : T), Compact φ → (∑ j, ∫ x, (d j φ) x *
      ((2*m*ν/(1-2*ν)) * (1 : M) i j * (∑ k, G k k x) +
        m * (G i j x + G j i x) - Ω.indicator (fun _ => axisymStress a b i j) x)) = 0) ∧
    (∀ i j, (fun x => (1/2 : ℝ)*(G i j x + G j i x)) =ᵐ[volume.restrict Ω] fun _ => A i j)

/-- **Theorem 1.2 (isolation of ellipsoids).** For every `c₀ < 0` there is `κ > 0` such that for all
    `c = a(1-2ν)/(b-a) ≤ c₀`: a bounded connected Lipschitz domain `Ω` with uniform strain that is close in
    volume to some ellipsoid `E`, `|E Δ Ω| ≤ κ (diam E/|E|^{1/3})⁻¹⁸ |E|`, is an ellipsoid. -/
theorem isolation (c₀ : ℝ) (hc₀ : c₀ < 0) : ∃ κ, 0 < κ ∧ ∀ (Ω : Set V), IsOpen Ω → Bornology.IsBounded Ω →
    IsPreconnected Ω → Ω.Nonempty → LipDom Ω →
    ∀ (ν m a b : ℝ), -1 < ν → ν < 1/2 → 0 < m → b ≠ a → a*(1-2*ν)/(b-a) ≤ c₀ → UniformStrain Ω ν m a b →
    ∀ (x₀ : V) (H : M), H.PosDef →
    volume.real (symmDiff (openQuad x₀ H) Ω) ≤ κ / Lam (openQuad x₀ H)^18 * volume.real (openQuad x₀ H) →
    ∃ (x₁ : V) (H₁ : M), H₁.PosDef ∧ Ω = openQuad x₁ H₁ := by
  obtain ⟨κ, hκ, h⟩ := OpenRange.near_pot (-1/(2*c₀))
  refine ⟨κ, hκ, fun Ω ho hb hconn hne hL ν m a b hn hn' hm hk hc ⟨u, G, A, gu, eu, hs⟩ x₀ H hH hv => ?_⟩
  have hc0 : a*(1-2*ν)/(b-a) < 0 := hc.trans_lt hc₀
  obtain ⟨p, d, A', b', e, hA', hF, hT⟩ := fields_weak ho hb hconn hne ν m a b hn hn' hm hk hc0 gu eu A hs
  refine h _ hc0 ?_ Ω ho hb hL hne p d hF A' b' e hA' hT x₀ H hH hv
  have q : ∀ x : ℝ, x < 0 → -1/(2*x) = 1/(2*(-x)) := fun x hx => by
    have := hx.ne; field_simp
  rw [q _ hc0, q _ hc₀]
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

end WholeV4

namespace OpenRange
open Pole (R)
open JohnV4 (openQuad Certificate)

theorem lam_low {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    0 < Lam Ω ∧ 1/1336336 ≤ Lam Ω^12 := by
  obtain ⟨z, hz⟩ := hne
  have hvf : volume Ω ≠ ⊤ := WholeV4.finiteVol hb
  have hv0 : 0 < volume.real Ω := ENNReal.toReal_pos (ho.measure_pos volume ⟨z, hz⟩).ne' hvf
  have hd0 : 0 ≤ eDiam Ω := Metric.diam_nonneg
  have hball : ∀ r, eDiam Ω < r → volume.real Ω ≤ r^3*(4*Real.pi/3) := by
    intro r hr
    have hr0 := hd0.trans_lt hr
    have h1 : volume Ω ≤ volume {x : V | R (x - z) < r} := measure_mono fun x hx =>
      (R_le_diam hb (subset_closure hx) (subset_closure hz)).trans_lt hr
    rw [ball_vol hr0] at h1
    exact ENNReal.toReal_le_of_le_ofReal (by have := Real.pi_pos; positivity) h1
  have hd : 0 < eDiam Ω := by
    rcases hd0.eq_or_lt with h | h
    · exfalso
      let r := min 1 (volume.real Ω/10)
      have hr : 0 < r := lt_min one_pos (by positivity)
      have h1 := hball r (by rw [← h]; exact hr)
      have h2 : r^3 ≤ r := by
        have : r ≤ 1 := min_le_left _ _
        calc r^3 ≤ r^1 := pow_le_pow_of_le_one hr.le this (by norm_num)
          _ = r := pow_one r
      have h3 : r ≤ volume.real Ω/10 := min_le_right _ _
      have := Real.pi_lt_d2; have := Real.pi_pos
      nlinarith
    · exact h
  have h1 := hball (2*eDiam Ω) (by linarith)
  have h2 : volume.real Ω ≤ 34*eDiam Ω^3 := by
    have := Real.pi_lt_d2
    have : 0 < eDiam Ω^3 := by positivity
    nlinarith
  have hw : 0 < (volume.real Ω)^(1/3:ℝ) := by positivity
  have hw3 : ((volume.real Ω)^(1/3:ℝ))^3 = volume.real Ω := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
  refine ⟨div_pos hd hw, ?_⟩
  have h3 : 1/34 ≤ Lam Ω^3 := by
    unfold Lam; rw [div_pow, hw3, div_le_div_iff₀ (by norm_num) hv0]; linarith
  calc (1/1336336:ℝ) = (1/34)^4 := by norm_num
    _ ≤ (Lam Ω^3)^4 := by gcongr
    _ = _ := by ring

theorem lam_cert {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) (D : Certificate Ω) :
    0 < Lam (openQuad D.c D.H) ∧ Lam (openQuad D.c D.H) ≤ Real.sqrt 3 * Lam Ω := by
  obtain ⟨X⟩ := axes D.gpd D.inverse
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ X.l Finset.univ_nonempty
  have hA : ∀ j, X.l j ≤ X.l k := fun j => hk j (Finset.mem_univ _)
  have hs := spread hb D X k
  obtain ⟨hE0, hEf⟩ := quad_vol (x0 := D.c) D.pd
  have hv0 : 0 < volume.real Ω := ENNReal.toReal_pos (ho.measure_pos volume hne).ne' (WholeV4.finiteVol hb)
  have hv : volume.real Ω ≤ volume.real (openQuad D.c D.H) := ENNReal.toReal_mono hEf (measure_mono D.sub)
  have hd0 : 0 ≤ eDiam Ω := Metric.diam_nonneg
  have hr : ∀ x ∈ openQuad D.c D.H, R (x - D.c) ≤ Real.sqrt (X.l k) := fun x hx => by
    apply Real.le_sqrt_of_sq_le
    have h1 := X.large hA (x - D.c)
    have h2 : Q D.H (x - D.c) < 1 := hx
    have := X.pos k
    nlinarith
  have hd : eDiam (openQuad D.c D.H) ≤ Real.sqrt 3 * eDiam Ω := by
    have h1 : eDiam (openQuad D.c D.H) ≤ 2*Real.sqrt (X.l k) := by
      apply Metric.diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [← R_dist]
      have e : x - y = (x - D.c) + -(y - D.c) := by abel
      have e2 : R (-(y - D.c)) = R (y - D.c) := by
        have := R_sq (-(y - D.c)); have h2 := R_sq (y - D.c)
        simp only [Pi.neg_apply, neg_sq] at this
        exact (sq_eq_sq₀ (R_nonneg _) (R_nonneg _)).mp (this.trans h2.symm)
      calc _ ≤ R (x - D.c) + R (-(y - D.c)) := by rw [e]; exact R_tri _ _
        _ ≤ _ := by rw [e2]; linarith [hr x hx, hr y hy]
    refine h1.trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt (X.pos k).le, Real.sq_sqrt (by norm_num)]
    linarith
  have hw : (volume.real Ω)^(1/3:ℝ) ≤ (volume.real (openQuad D.c D.H))^(1/3:ℝ) := by gcongr
  have hEb : Bornology.IsBounded (openQuad D.c D.H) := by
    refine (Metric.isBounded_closedBall (x := D.c) (r := Real.sqrt (X.l k))).subset fun x hx => ?_
    rw [mem_closedBall_iff_norm]
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    rw [Real.norm_eq_abs]; exact (coord_le_R _ j).trans (hr x hx)
  refine ⟨(lam_low (JohnV4.openQ _ _) hEb (hne.mono D.sub)).1, ?_⟩
  unfold Lam
  rw [← mul_div_assoc]
  have hw0 : 0 < (volume.real Ω)^(1/3:ℝ) := by positivity
  exact div_le_div₀ (by positivity) hd hw0 hw

end OpenRange

namespace WholeV4
open OpenRange (Lam LipDom lam_low lam_cert)
open JohnV4 (openQuad)

/-- **Theorem 1.3 (beyond `c = -1`).** There is an absolute constant `ε₀ > 0` such that every bounded connected
    Lipschitz domain with uniform strain and `-1 < c < -1 + ε₀ Λ⁻¹²`, `Λ = diam Ω/|Ω|^{1/3}`, is an ellipsoid. -/
theorem beyond : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (Ω : Set V), IsOpen Ω → Bornology.IsBounded Ω →
    IsPreconnected Ω → Ω.Nonempty → LipDom Ω →
    ∀ (ν m a b : ℝ), -1 < ν → ν < 1/2 → 0 < m → b ≠ a → -1 < a*(1-2*ν)/(b-a) →
    a*(1-2*ν)/(b-a) < -1 + ε₀/Lam Ω^12 → UniformStrain Ω ν m a b →
    ∃ (x₁ : V) (H₁ : M), H₁.PosDef ∧ Ω = openQuad x₁ H₁ := by
  obtain ⟨κ, hκ, iso⟩ := isolation (-1/2) (by norm_num)
  have hp := Real.pi_pos
  let C1 := 8*Real.pi/3*(648*Real.pi^2)^(3/2 : ℝ)
  have hC1 : 0 < C1 := by positivity
  let ε1 := (κ/(3^9*C1))^(2/5:ℝ)
  have hε1 : 0 < ε1 := by positivity
  refine ⟨min (1/10^8) ε1, lt_min (by norm_num) hε1, fun Ω ho hb hconn hne hL ν m a b hn hn' hm hk h1 h2 hU => ?_⟩
  obtain ⟨hΛ, hΛ12⟩ := lam_low ho hb hne
  obtain ⟨D⟩ := JohnV4.john ho hb hne
  obtain ⟨hE0, hE⟩ := lam_cert ho hb hne D
  have hU' := hU
  obtain ⟨u, G, A, gu, eu, hs⟩ := hU'
  set c := a*(1-2*ν)/(b-a) with hc
  set L := Lam Ω with hLd
  have t0 : 0 < 1 + c := by linarith
  have t1 : 1 + c ≤ ε1/L^12 := by
    have : min (1/10^8) ε1/L^12 ≤ ε1/L^12 := by gcongr; exact min_le_right _ _
    linarith
  have t2 : 1 + c ≤ 1/2 := by
    have h3 : min (1/10^8) ε1/L^12 ≤ (1/10^8)/(1/1336336) := by gcongr; exact min_le_left _ _
    have : (1/10^8:ℝ)/(1/1336336) ≤ 1/2 := by norm_num
    linarith
  refine iso Ω ho hb hconn hne hL ν m a b hn hn' hm hk (by linarith) hU D.c D.H D.pd ?_
  have hvf := finiteVol hb
  have hv0 : 0 < volume.real Ω := ENNReal.toReal_pos (ho.measure_pos volume hne).ne' hvf
  obtain ⟨-, hEf⟩ := OpenRange.quad_vol (x0 := D.c) D.pd
  have hv : volume.real Ω ≤ volume.real (openQuad D.c D.H) := ENNReal.toReal_mono hEf (measure_mono D.sub)
  have hsd : symmDiff (openQuad D.c D.H) Ω = openQuad D.c D.H \ Ω := by
    rw [Set.symmDiff_def, sdiff_eq_empty.mpr D.sub, union_empty]
  rw [hsd]
  have g := (OpenRange.gapD ho hb hne D (fieldData_weak ho hb hconn hne ν m a b hn hn' hm hk gu eu A hs D) h1 (by linarith)).1
  rw [div_le_iff₀ hv0] at g
  have e1 : (2/3*(1+c))^(5/2:ℝ) ≤ κ/(3^9*C1)/L^30 := by
    calc (2/3*(1+c))^(5/2:ℝ) ≤ (ε1/L^12)^(5/2:ℝ) := by gcongr; linarith
      _ = _ := by
        rw [Real.div_rpow hε1.le (by positivity)]
        simp only [ε1]
        have h4 : (L^12)^(5/2:ℝ) = L^30 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hΛ.le, ← Real.rpow_natCast]; norm_num
        rw [h4, ← Real.rpow_mul (by positivity)]
        norm_num
  have e2 : Lam (openQuad D.c D.H)^18 ≤ 3^9*L^18 := by
    calc _ ≤ (Real.sqrt 3*L)^18 := by gcongr
      _ = (Real.sqrt 3^2)^9*L^18 := by ring
      _ = _ := by rw [Real.sq_sqrt (by norm_num)]
  calc _ ≤ C1*L^12*(2/3*(1+c))^(5/2:ℝ)*volume.real Ω := g
    _ ≤ C1*L^12*(κ/(3^9*C1)/L^30)*volume.real Ω := by gcongr
    _ = κ/(3^9*L^18)*volume.real Ω := by field_simp
    _ ≤ κ/Lam (openQuad D.c D.H)^18*volume.real Ω := by gcongr
    _ ≤ _ := by gcongr

end WholeV4
