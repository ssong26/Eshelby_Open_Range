import Norm
import Weak

/-! Theorem 1.2: ellipsoids are isolated from other inclusions with uniform strain when `c < 0`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)
open JohnV4 (openQuad)

theorem kap_hom (δ : ℝ) {r : ℝ} (hr : 0 < r) (z : V) : kap δ (r • z) = r⁻¹ * kap δ z := by
  unfold kap
  rw [R_smul _ _ hr, Pi.smul_apply, smul_eq_mul]
  rcases (R_nonneg z).eq_or_lt with h | h
  · rw [← h]; simp
  · have hp := Real.pi_pos
    field_simp

theorem f_hom {r : ℝ} (hr : 0 < r) (z : V) : Pole.f (r • z) = (r^2)⁻¹ * Pole.f z := by
  unfold Pole.f
  rw [R_smul _ _ hr, Pi.smul_apply, smul_eq_mul]
  rcases (R_nonneg z).eq_or_lt with h | h
  · rw [← h]; simp
  · have hp := Real.pi_pos
    field_simp

theorem quad_vol {x0 : V} {H : Mat} (hH : H.PosDef) : 0 < volume.real (openQuad x0 H) ∧ volume (openQuad x0 H) ≠ ⊤ := by
  have e : volume (openQuad x0 H) = volume (V4.ell H) := by
    rw [← measure_preimage_add volume x0 (openQuad x0 H)]
    congr 1; ext y
    change (x0 + y - x0) ⬝ᵥ (H *ᵥ (x0 + y - x0)) < 1 ↔ _
    rw [add_sub_cancel_left]; rfl
  rw [Measure.real, e, ell_vol hH]
  have := hH.det_pos; have := Real.pi_pos
  exact ⟨by rw [ENNReal.toReal_ofReal (by positivity)]; positivity, ENNReal.ofReal_ne_top⟩

theorem det_of_vol {G : Mat} (hG : G.PosDef) (h : volume (EG G) = 1) : Real.sqrt G.det = 3/(4*Real.pi) := by
  have hp := Real.pi_pos
  have h1 : volume (EG G) = ENNReal.ofReal (4*Real.pi/3 * Real.sqrt (G⁻¹.det)⁻¹) := ell_vol hG.inv
  rw [h, eq_comm, ENNReal.ofReal_eq_one, det_nonsing_inv, Ring.inverse_eq_inv', inv_inv] at h1
  rw [eq_div_iff (by positivity)]; linarith

theorem res_quad (x0 : V) (H : Mat) (r : ℝ) (y : V) :
    x0 + r • y ∈ openQuad x0 H ↔ y ⬝ᵥ (((r^2) • H) *ᵥ y) < 1 := by
  change (x0 + r • y - x0) ⬝ᵥ (H *ᵥ (x0 + r • y - x0)) < 1 ↔ _
  rw [add_sub_cancel_left, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_mulVec, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, ← pow_two]

set_option maxHeartbeats 1600000 in
/-- Theorem 1.2 for the potentials -/
theorem near_pot (δ0 : ℝ) : ∃ κ, 0 < κ ∧ ∀ c : ℝ, c < 0 → -1/(2*c) ≤ δ0 → ∀ (Ω : Set V), IsOpen Ω →
    Bornology.IsBounded Ω → LipDom Ω → Ω.Nonempty → ∀ (p : V) (d : ℝ),
    (∀ x ∈ Ω, conv (chi Ω) Pole.f x = p ⬝ᵥ x + d) → ∀ (A : Mat) (b : V) (e : ℝ), Aᵀ = A →
    (∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) → ∀ (x0 : V) (H : Mat), H.PosDef →
    volume.real (symmDiff (openQuad x0 H) Ω) ≤ κ / Lam (openQuad x0 H)^18 * volume.real (openQuad x0 H) →
    ∃ (x1 : V) (H1 : Mat), H1.PosDef ∧ Ω = openQuad x1 H1 := by
  obtain ⟨κ', hκ', main⟩ := near_norm δ0
  let κ1 := min κ' 1
  have hκ1 : 0 < κ1 := lt_min hκ' one_pos
  refine ⟨κ1^3, by positivity, fun c hc hcδ Ω ho hb hL hn p d hF A b e hA hT x0 H hH hv => ?_⟩
  have hp := Real.pi_pos
  obtain ⟨hv0, hvf⟩ := quad_vol (x0 := x0) hH
  set E := openQuad x0 H with hE
  set v := volume.real E with hvd
  let r := v^(1/3:ℝ)
  have hr : 0 < r := by positivity
  have hr3 : r^3 = v := by simp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul hv0.le]; norm_num
  have hEv : volume E = ENNReal.ofReal (r^3) := by rw [hr3, hvd, Measure.real, ENNReal.ofReal_toReal hvf]
  -- the ellipsoid at volume 1
  let H' : Mat := (r^2) • H
  have hH' : H'.PosDef := hH.smul (by positivity)
  have hH'u : IsUnit H'.det := isUnit_iff_ne_zero.mpr hH'.det_pos.ne'
  let G := H'⁻¹
  have hG : G.PosDef := hH'.inv
  have hGi : G⁻¹ = H' := nonsing_inv_nonsing_inv _ hH'u
  have hEG : res x0 r E = EG G := by
    ext y
    change x0 + r • y ∈ openQuad x0 H ↔ y ⬝ᵥ (G⁻¹ *ᵥ y) < 1
    rw [hGi]; exact res_quad x0 H r y
  have hvol1 : volume (EG G) = 1 := by
    rw [← hEG, res_vol x0 hr, hEv, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]
  have hdet : Real.sqrt G.det = 3/(4*Real.pi) := det_of_vol hG hvol1
  obtain ⟨B, s, a, w, hN, hwR, hw⟩ := nrm hG hdet
  have ha : 0 < a := by linarith [hN.a1]
  -- the diameter
  have hEb : Bornology.IsBounded E := by
    have h1 := EG_bdd hG
    rw [← hEG, res_eq x0 hr.ne'] at h1
    have h2 := (h1.isCompact_closure.image (resH x0 hr.ne').continuous).isBounded
    refine h2.subset fun x hx => ⟨(resH x0 hr.ne').symm x, subset_closure ?_, (resH x0 hr.ne').apply_symm_apply x⟩
    change resH x0 hr.ne' ((resH x0 hr.ne').symm x) ∈ E
    rw [(resH x0 hr.ne').apply_symm_apply]; exact hx
  have hcl : ∀ σ : ℝ, σ^2 = 1 → x0 + r • (σ • w) ∈ closure E := by
    intro σ hσ
    have ht : Tendsto (fun t : ℝ => x0 + r • (t • (σ • w))) (𝓝[<] 1) (𝓝 (x0 + r • (σ • w))) := by
      have h1 : Continuous fun t : ℝ => x0 + r • (t • (σ • w)) := by fun_prop
      have := h1.tendsto 1; rw [one_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 by norm_num)] with t ht
    change t • (σ • w) ∈ res x0 r E
    rw [hEG]
    change (t • (σ • w)) ⬝ᵥ (G⁻¹ *ᵥ (t • (σ • w))) < 1
    simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, hw]
    have h1 := ht.1; have h2 := ht.2
    have : t*(t*(σ*(σ*1))) = t^2 := by rw [show t*(t*(σ*(σ*1))) = t^2*σ^2 by ring, hσ, mul_one]
    have h3 : t^2 < 1 := by nlinarith
    linarith
  have hLam2 : 2*a ≤ Lam E := by
    have h1 := R_le_diam hEb (hcl 1 (by norm_num)) (hcl (-1) (by norm_num))
    have h2 : x0 + r • ((1:ℝ) • w) - (x0 + r • ((-1:ℝ) • w)) = (2*r) • w := by
      ext i; simp; ring
    rw [h2, R_smul _ _ (by positivity), hwR] at h1
    change 2*a ≤ eDiam E/r
    rw [le_div_iff₀ hr]; nlinarith
  have hLam : a ≤ Lam E := by linarith
  set L := Lam E with hLd
  have hL0 : 0 < L := ha.trans_le hLam
  let ϱ := κ1/L^6
  have hϱ : 0 < ϱ := by positivity
  have hϱa : ϱ*a^6 ≤ κ' := by
    calc ϱ*a^6 ≤ ϱ*L^6 := by gcongr
      _ = κ1 := by simp only [ϱ]; field_simp
      _ ≤ κ' := min_le_left _ _
  have hΩf : volume Ω ≠ ⊤ := WholeV4.finiteVol hb
  have hS : volume (symmDiff E Ω) ≤ ENNReal.ofReal (ϱ^3*r^3) := by
    have hSf : volume (symmDiff E Ω) ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hvf, hΩf⟩) ((measure_mono symmDiff_subset_union).trans (measure_union_le _ _))
    rw [← ENNReal.ofReal_toReal hSf]
    apply ENNReal.ofReal_le_ofReal
    refine hv.trans (le_of_eq ?_)
    rw [hr3]; simp only [ϱ]; field_simp
  have hres : ∀ S ⊆ symmDiff E Ω, volume (res x0 r S) ≤ ENNReal.ofReal (ϱ^3) := by
    intro S hSs
    rw [res_vol x0 hr]
    calc _ ≤ ENNReal.ofReal ((r^3)⁻¹) * ENNReal.ofReal (ϱ^3*r^3) := by
          gcongr; exact (measure_mono hSs).trans hS
      _ = _ := by rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp
  let Ω' := res x0 r Ω
  have d1 : volume (EG G \ Ω') ≤ ENNReal.ofReal (ϱ^3) := by
    rw [← hEG]; exact hres (E \ Ω) (fun x hx => Or.inl hx)
  have d2 : volume (Ω' \ EG G) ≤ ENNReal.ofReal (ϱ^3) := by
    rw [← hEG]; exact hres (Ω \ E) (fun x hx => Or.inr hx)
  have hϱ1 : ϱ^3 ≤ 1 := by
    have h1 : 1 ≤ L := by linarith [hN.a1]
    have h2 : ϱ ≤ 1 := by
      simp only [ϱ]; rw [div_le_one (by positivity)]
      exact (min_le_right _ _).trans (one_le_pow₀ h1)
    exact pow_le_one₀ hϱ.le h2
  have hΩ'v : volume Ω' ≤ 2 := by
    calc volume Ω' ≤ volume (EG G ∪ (Ω' \ EG G)) := measure_mono fun x hx => by
          by_cases h : x ∈ EG G
          · exact Or.inl h
          · exact Or.inr ⟨hx, h⟩
      _ ≤ 1 + ENNReal.ofReal (ϱ^3) := (measure_union_le _ _).trans (by rw [hvol1]; gcongr)
      _ ≤ 1 + 1 := by gcongr; exact ENNReal.ofReal_le_one.mpr hϱ1
      _ = 2 := by norm_num
  obtain ⟨y0, G', hG', hΩ'⟩ := main c hc hcδ Ω' (res_open x0 hr ho) (res_bdd x0 hr hb) (res_lip x0 hr hL) (res_ne x0 hr hn) hΩ'v
    p (r⁻¹*(p ⬝ᵥ x0 + d)) (fun y hy => by
      rw [res_conv x0 hr Ω (inv_ne_zero (pow_ne_zero 2 hr.ne')) (f_hom hr) y, hF _ hy, dotProduct_add, dotProduct_smul, smul_eq_mul]
      field_simp; ring)
    A (r⁻¹ • (b + A *ᵥ x0 + x0 ᵥ* A)) ((r^2)⁻¹ * quad A b e x0) hA (fun y hy => by
      have h1 := hT _ hy
      rw [TT_kap hc.ne] at h1 ⊢
      rw [quad_res A b e x0 r hr y, res_conv x0 hr Ω (inv_ne_zero hr.ne') (kap_hom _ hr) y,
        show (r⁻¹*r^3)⁻¹ = (r^2)⁻¹ by field_simp, ← mul_add, h1, mul_zero])
    G B s a hN ϱ hϱ hϱa d1 d2
  refine ⟨x0 + r • y0, (r^2)⁻¹ • G'⁻¹, hG'.inv.smul (by positivity), ?_⟩
  ext x
  have h1 : x ∈ Ω ↔ r⁻¹ • (x - x0) ∈ Ω' := by
    change _ ↔ x0 + r • _ ∈ Ω; rw [res_back x0 hr]
  rw [h1, hΩ']
  change (r⁻¹ • (x-x0) - y0) ⬝ᵥ (G'⁻¹ *ᵥ (r⁻¹ • (x-x0) - y0)) < 1 ↔
    (x - (x0 + r • y0)) ⬝ᵥ (((r^2)⁻¹ • G'⁻¹) *ᵥ (x - (x0 + r • y0))) < 1
  have h2 : r⁻¹ • (x-x0) - y0 = r⁻¹ • (x - (x0 + r • y0)) := by
    rw [← sub_sub, smul_sub r⁻¹ (x - x0), smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [h2]
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_mulVec]
  rw [← mul_assoc, ← mul_inv, ← pow_two]

end OpenRange
