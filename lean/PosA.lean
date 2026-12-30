import Layer
import Iso
import Energy

/-! Lemma 5.1, part 2: the quadratic part of the interior field is positive definite.
    `E(h) = ⟨χ(·+h) - χ, T(χ(·+h) - χ)⟩` satisfies `E(2h) ≤ 4 E(h)`, and `E(h) = 2|Ω| h·Ah + O(|h|^{11/4})`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem int4 {f g h k : V → ℝ} (i1 : Integrable f) (i2 : Integrable g) (i3 : Integrable h) (i4 : Integrable k) :
    ∫ x, (f x + g x - h x - k x) = (∫ x, f x) + (∫ x, g x) - (∫ x, h x) - ∫ x, k x := by
  have a := integral_sub ((i1.add i2).sub i3) i4
  have b := integral_sub (i1.add i2) i3
  have c := integral_add i1 i2
  rw [← c]; simp only [Pi.add_apply, Pi.sub_apply] at a b ⊢
  rw [a, b]

/-- the energy form -/
def fm (c : ℝ) (σ τ : V → ℝ) : ℝ := ∫ x, σ x * TT c τ x

theorem fm_int {c : ℝ} {σ τ : V → ℝ} (hσ : Density σ) (hτ : Density τ) : Integrable fun x => σ x * TT c τ x := by
  obtain ⟨C, hC⟩ := hσ.bound
  have hK := hσ.supp.isCompact
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (TT_cont hτ c).continuousOn
  have h1 : Integrable fun x => (tsupport σ).indicator (fun _ => C*M) x :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  refine h1.mono' (hσ.meas.aestronglyMeasurable.mul (TT_cont hτ c).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ tsupport σ
  · rw [indicator_of_mem hx, norm_mul]
    exact mul_le_mul (hC x) (hM x hx) (norm_nonneg _) ((abs_nonneg _).trans (hC x))
  · rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]; simp

theorem TT_add {c : ℝ} {σ τ : V → ℝ} (hσ : Density σ) (hτ : Density τ) (x : V) :
    TT c (fun y => σ y + τ y) x = TT c σ x + TT c τ x := by
  unfold TT Pole.conv
  rw [← add_div, ← integral_add (Pole.absolute hσ (Pole.kLI c) x) (Pole.absolute hτ (Pole.kLI c) x)]
  congr 2; ext y; ring

theorem TT_sub {c : ℝ} {σ τ : V → ℝ} (hσ : Density σ) (hτ : Density τ) (x : V) :
    TT c (fun y => σ y - τ y) x = TT c σ x - TT c τ x := by
  unfold TT Pole.conv
  rw [← sub_div, ← integral_sub (Pole.absolute hσ (Pole.kLI c) x) (Pole.absolute hτ (Pole.kLI c) x)]
  congr 2; ext y; ring

def sf (h : V) (σ : V → ℝ) : V → ℝ := fun x => σ (x + h)

theorem TT_sf (c : ℝ) (h : V) (σ : V → ℝ) (x : V) : TT c (sf h σ) x = TT c σ (x + h) := by
  unfold TT Pole.conv sf
  congr 1
  rw [← integral_add_right_eq_self (fun y => Pole.k c (x + h - y) * σ y) h]
  congr 1; ext y; congr 2; abel

theorem fm_sf (c : ℝ) (h : V) (σ τ : V → ℝ) : fm c (sf h σ) (sf h τ) = fm c σ τ := by
  unfold fm; simp only [TT_sf]
  exact integral_add_right_eq_self (fun x => σ x * TT c τ x) h

theorem parallelogram {c : ℝ} {σ τ : V → ℝ} (hσ : Density σ) (hτ : Density τ) :
    fm c (fun y => σ y + τ y) (fun y => σ y + τ y) + fm c (fun y => σ y - τ y) (fun y => σ y - τ y) =
      2*fm c σ σ + 2*fm c τ τ := by
  have i1 := fm_int (c := c) hσ hσ; have i2 := fm_int (c := c) hτ hτ
  have i3 := fm_int (c := c) hσ hτ; have i4 := fm_int (c := c) hτ hσ
  unfold fm; simp only [TT_add hσ hτ, TT_sub hσ hτ]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((i1.const_mul 2)) (i2.const_mul 2), ← integral_add]
  · congr 1; ext x; ring
  · refine ((i1.add i2).add (i3.add i4)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply]; ring
  · refine ((i1.add i2).sub (i3.add i4)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.sub_apply]; ring

theorem sub_dens {σ τ : V → ℝ} (hσ : Density σ) (hτ : Density τ) : Density (fun x => σ x - τ x) := by
  obtain ⟨C, hC⟩ := hσ.bound; obtain ⟨D, hD⟩ := hτ.bound
  exact ⟨hσ.meas.sub hτ.meas, ⟨C + D, fun y => (norm_sub_le _ _).trans (add_le_add (hC y) (hD y))⟩, hσ.supp.sub hτ.supp⟩

section
variable {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) {c : ℝ} (hc : c < 0)

def dh (Ω : Set V) (h : V) : V → ℝ := fun x => sf h (chi Ω) x - chi Ω x
def En (c : ℝ) (Ω : Set V) (h : V) : ℝ := fm c (dh Ω h) (dh Ω h)

theorem sf_chi (h : V) (Ω : Set V) : sf h (chi Ω) = chi ((fun x => x + h) ⁻¹' Ω) := rfl

include ho hb
theorem sf_dens (h : V) : Density (sf h (chi Ω)) := by
  rw [sf_chi]
  refine chi_density (ho.preimage (by fun_prop)).measurableSet ?_
  have h1 := (Homeomorph.addRight h).isCompact_preimage.mpr hb.isCompact_closure
  exact h1.isBounded.subset fun y hy => subset_closure (s := Ω) hy

theorem dh_dens (h : V) : Density (dh Ω h) := sub_dens (sf_dens ho hb h) (chi_density ho.measurableSet hb)

include hc
theorem En_double (h : V) : En c Ω ((2:ℝ) • h) ≤ 4*En c Ω h := by
  have d1 := dh_dens ho hb h
  have d3 : Density (sf h (sf h (chi Ω))) := by
    have e3 : sf h (sf h (chi Ω)) = sf (h+h) (chi Ω) := by ext x; simp only [sf, add_assoc]
    rw [e3]; exact sf_dens ho hb _
  have d2 : Density (sf h (dh Ω h)) := sub_dens d3 (sf_dens ho hb h)
  have e : dh Ω ((2:ℝ) • h) = fun x => sf h (dh Ω h) x + dh Ω h x := by
    ext x; simp only [dh, sf, two_smul, add_assoc]; ring
  have h1 := parallelogram (c := c) d2 d1
  have h2 := (energy_pos (sub_dens d2 d1) hc).1
  rw [fm_sf] at h1
  unfold En; rw [e]
  change 0 ≤ fm c _ _ at h2
  linarith

theorem En_pos (hn : Ω.Nonempty) {h : V} (hh : h ≠ 0) : 0 < En c Ω h := by
  obtain ⟨h1, h2⟩ := energy_pos (dh_dens ho hb h) hc
  refine lt_of_le_of_ne h1 fun h0 => ?_
  have h3 := h2 h0.symm
  -- `Ω` would be invariant under the translation `h`
  have hO : IsOpen ((fun x : V => x + h) ⁻¹' Ω) := ho.preimage (by fun_prop)
  obtain ⟨M, hM⟩ := hb.isCompact_closure.exists_isMaxOn (hn.mono subset_closure)
    (show Continuous fun x : V => x ⬝ᵥ h by unfold dotProduct; fun_prop).continuousOn
  have h4 : Ω ⊆ closure ((fun x : V => x + h) ⁻¹' Ω) := by
    apply ae_open_sub ho
    filter_upwards [h3] with x hx hxΩ
    by_contra hc'
    have hc2 : x + h ∉ Ω := hc'
    simp [dh, sf, chi, hxΩ, hc2] at hx
  have h5 : closure Ω ⊆ closure ((fun x : V => x + h) ⁻¹' Ω) := closure_minimal h4 isClosed_closure
  have h6 : M + h ∈ closure Ω := by
    have := h5 hM.1
    have hs : closure ((fun x : V => x + h) ⁻¹' Ω) ⊆ (fun x : V => x + h) ⁻¹' closure Ω :=
      closure_minimal (preimage_mono subset_closure) (isClosed_closure.preimage (by fun_prop))
    exact hs this
  have h7 : (M + h) ⬝ᵥ h ≤ M ⬝ᵥ h := hM.2 h6
  rw [add_dotProduct, dot_self_R] at h7
  have := Pole.rpos hh
  nlinarith

theorem En_dyadic (h : V) (n : ℕ) : En c Ω h ≤ 4^n * En c Ω ((2^n:ℝ)⁻¹ • h) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := En_double ho hb hc ((2^(n+1):ℝ)⁻¹ • h)
    rw [smul_smul, show (2:ℝ)*(2^(n+1))⁻¹ = (2^n)⁻¹ by rw [pow_succ]; field_simp] at h1
    calc _ ≤ _ := ih
      _ ≤ 4^n*(4*En c Ω ((2^(n+1):ℝ)⁻¹ • h)) := by gcongr
      _ = _ := by ring

/-- the energy in terms of the interior field -/
theorem En_eq {A : Mat} {b : V} {e : ℝ} (hA : Aᵀ = A) (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) (h : V) :
    En c Ω h = 2*volume.real Ω*(h ⬝ᵥ (A *ᵥ h)) -
      ∫ x in Ω, ((TT c (chi Ω) (x+h) + quad A b e (x+h)) + (TT c (chi Ω) (x-h) + quad A b e (x-h))) := by
  have dχ := chi_density ho.measurableSet hb
  have ds := sf_dens ho hb h
  have hT := TT_cont dχ c
  have hfin := WholeV4.finiteVol hb
  have onΩ : ∀ g : V → ℝ, Continuous g → IntegrableOn g Ω := fun g hg =>
    (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have i1 := fm_int (c := c) ds ds; have i2 := fm_int (c := c) dχ dχ
  have i3 := fm_int (c := c) ds dχ; have i4 := fm_int (c := c) dχ ds
  have e1 : En c Ω h = fm c (sf h (chi Ω)) (sf h (chi Ω)) + fm c (chi Ω) (chi Ω) - fm c (sf h (chi Ω)) (chi Ω) - fm c (chi Ω) (sf h (chi Ω)) := by
    unfold En fm dh; simp only [TT_sub ds dχ]
    rw [← int4 i1 i2 i3 i4]
    congr 1; ext x; ring
  have e2 : fm c (sf h (chi Ω)) (chi Ω) = ∫ x in Ω, TT c (chi Ω) (x - h) := by
    rw [← chi_int ho.measurableSet]
    unfold fm
    rw [← integral_add_right_eq_self (fun x => chi Ω x * TT c (chi Ω) (x - h)) h]
    simp only [add_sub_cancel_right]; rfl
  have e3 : fm c (chi Ω) (sf h (chi Ω)) = ∫ x in Ω, TT c (chi Ω) (x + h) := by
    rw [← chi_int ho.measurableSet]; unfold fm; simp only [TT_sf]
  have e4 : fm c (chi Ω) (chi Ω) = ∫ x in Ω, TT c (chi Ω) x := chi_int ho.measurableSet _
  rw [e1, fm_sf, e2, e3, e4]
  have hq : ∀ x, quad A b e (x+h) + quad A b e (x-h) = 2*quad A b e x + 2*(h ⬝ᵥ (A *ᵥ h)) := by
    intro x; unfold quad
    simp only [mulVec_add, mulVec_sub, dotProduct_add, add_dotProduct, dotProduct_sub, sub_dotProduct]; ring
  have j1 := onΩ _ hT
  have j2 := onΩ _ (hT.comp (show Continuous fun x : V => x + h by fun_prop))
  have j3 := onΩ _ (hT.comp (show Continuous fun x : V => x - h by fun_prop))
  have key : ∫ x in Ω, ((TT c (chi Ω) (x+h) + quad A b e (x+h)) + (TT c (chi Ω) (x-h) + quad A b e (x-h))) =
      (∫ x in Ω, TT c (chi Ω) (x+h)) + (∫ x in Ω, TT c (chi Ω) (x-h)) - 2*(∫ x in Ω, TT c (chi Ω) x) + 2*volume.real Ω*(h ⬝ᵥ (A *ᵥ h)) := by
    have : ∫ x in Ω, ((TT c (chi Ω) (x+h) + quad A b e (x+h)) + (TT c (chi Ω) (x-h) + quad A b e (x-h))) =
        ∫ x in Ω, ((TT c (chi Ω) (x+h) + TT c (chi Ω) (x-h) - 2*TT c (chi Ω) x) + 2*(h ⬝ᵥ (A *ᵥ h))) := by
      refine setIntegral_congr_fun ho.measurableSet fun x hx => ?_
      have a1 := hq x; have a2 := hK x hx
      linarith
    rw [this, integral_add, integral_sub, integral_add, integral_const_mul, setIntegral_const, smul_eq_mul]
    · ring
    · exact j2
    · exact j3
    · exact j2.add j3
    · exact j1.const_mul 2
    · exact (j2.add j3).sub (j1.const_mul 2)
    · exact integrableOn_const hfin
  rw [key]; ring
end

/-- `A` is positive definite, for `|Ω| ≤ 2` -/
theorem posA_two {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty) (hv : volume Ω ≤ 2)
    {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ} (hA : Aᵀ = A) (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) :
    A.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial, hA]) fun h hh => ?_
  rw [star_trivial]
  obtain ⟨C1, hC1, hgr⟩ := theta_grow (-1/(2*c))
  obtain ⟨C2, r0, hC2, hr0, hlay⟩ := layer ho hb hL
  obtain ⟨Am, hAm⟩ := ent A
  have hAm0 : 0 ≤ Am := (abs_nonneg _).trans (hAm 0 0)
  have hE := En_pos ho hb hc hn hh
  have hvf := WholeV4.finiteVol hb
  have hv0 : 0 < volume.real Ω := ENNReal.toReal_pos (ho.measure_pos volume hn).ne' hvf
  let Th := fun x => TT c (chi Ω) x + quad A b e x
  have hThc : Continuous Th := (TT_cont (chi_density ho.measurableSet hb) c).add (quad_smooth A b e).continuous
  -- the boundary term
  have bd : ∀ k : V, ‖k‖ ≤ r0 → ‖k‖ ≤ 1 → |∫ x in Ω, Th (x + k)| ≤ C1*(1+Am)*C2*(‖k‖^(7/4:ℝ)*‖k‖) := by
    intro k hk hk1
    let S := {x | x ∈ Ω ∧ x + k ∉ Ω}
    have hSm : MeasurableSet S := ho.measurableSet.inter
      ((ho.preimage (show Continuous fun x : V => x + k by fun_prop)).measurableSet.compl)
    have hSf : volume S ≠ ⊤ := ne_top_of_le_ne_top hvf (measure_mono fun x hx => hx.1)
    have h1 : ∫ x in Ω, Th (x + k) = ∫ x in S, Th (x + k) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := S) (t := Ω) ho.measurableSet (fun x hx => hx.1) ?_
      intro x hx
      have : x + k ∈ Ω := by by_contra hh; exact hx.2 ⟨hx.1, hh⟩
      exact hK _ this
    rw [h1]
    have h2 := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := S) (f := fun x => Th (x+k)) (C := C1*(1+Am)*‖k‖^(7/4:ℝ))
      (lt_top_iff_ne_top.mpr hSf) (fun x hx => by
        have := hgr c hc le_rfl Ω ho hb hv A b e hA hK Am hAm x hx.1 (x+k) (by rw [add_sub_cancel_left]; exact hk1)
        rw [add_sub_cancel_left] at this; exact this)
    rw [Real.norm_eq_abs] at h2
    refine h2.trans ?_
    calc _ ≤ C1*(1+Am)*‖k‖^(7/4:ℝ)*(C2*‖k‖) := by gcongr; exact hlay k hk
      _ = _ := by ring
  by_contra hneg
  have hneg' : h ⬝ᵥ (A *ᵥ h) ≤ 0 := not_lt.mp hneg
  let D := 2*(C1*(1+Am)*C2)
  have hD : 0 < D := by positivity
  have key : ∀ n : ℕ, ‖(2^n:ℝ)⁻¹ • h‖ ≤ min r0 1 → En c Ω h ≤ D*‖h‖^2*‖(2^n:ℝ)⁻¹ • h‖^(3/4:ℝ) := by
    intro n hmin
    set k := (2^n:ℝ)⁻¹ • h with hk
    have h1 := En_dyadic ho hb hc h n
    rw [← hk, En_eq ho hb hc hA hK k] at h1
    have b1 := bd k (hmin.trans (min_le_left _ _)) (hmin.trans (min_le_right _ _))
    have b2 := bd (-k) (by rw [norm_neg]; exact hmin.trans (min_le_left _ _)) (by rw [norm_neg]; exact hmin.trans (min_le_right _ _))
    rw [norm_neg] at b2
    have onΩ : ∀ g : V → ℝ, Continuous g → IntegrableOn g Ω := fun g hg =>
      (hg.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
    have e1 : ∫ x in Ω, ((TT c (chi Ω) (x+k) + quad A b e (x+k)) + (TT c (chi Ω) (x-k) + quad A b e (x-k))) =
        (∫ x in Ω, Th (x + k)) + ∫ x in Ω, Th (x + -k) := by
      have q := integral_add (onΩ (fun x => Th (x + k)) (hThc.comp (show Continuous fun x : V => x + k by fun_prop)))
        (onΩ (fun x => Th (x + -k)) (hThc.comp (show Continuous fun x : V => x + -k by fun_prop)))
      rw [← q]; simp only [Th, sub_eq_add_neg]
    rw [e1] at h1
    have hq : k ⬝ᵥ (A *ᵥ k) ≤ 0 := by
      rw [hk]; simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [← mul_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg'
    have hnk : ‖k‖ = (2^n:ℝ)⁻¹*‖h‖ := by rw [hk, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hk0 : 0 < ‖k‖ := by rw [hnk]; have := norm_pos_iff.mpr hh; positivity
    have e2 : ‖k‖^(7/4:ℝ)*‖k‖ = ‖k‖^2*‖k‖^(3/4:ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_add hk0]
      nth_rewrite 2 [← Real.rpow_one ‖k‖]; rw [← Real.rpow_add hk0]; norm_num
    rw [e2] at b1 b2
    have h3 : 2*volume.real Ω*(k ⬝ᵥ (A *ᵥ k)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hq
    calc En c Ω h ≤ 4^n*(D*(‖k‖^2*‖k‖^(3/4:ℝ))) := by
          refine h1.trans ?_
          gcongr
          simp only [D]
          linarith [(abs_le.mp b1).1, (abs_le.mp b2).1]
      _ = D*(4^n*‖k‖^2)*‖k‖^(3/4:ℝ) := by ring
      _ = _ := by
        congr 2
        rw [hnk, mul_pow, inv_pow, ← pow_mul, mul_comm n 2, pow_mul]; norm_num
  have t1 : Tendsto (fun n : ℕ => ‖(2^n:ℝ)⁻¹ • h‖) atTop (𝓝 0) := by
    have t0 : Tendsto (fun n : ℕ => (2^n:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have := (t0.smul_const h).norm; simpa using this
  have t2 : Tendsto (fun n : ℕ => D*‖h‖^2*‖(2^n:ℝ)⁻¹ • h‖^(3/4:ℝ)) atTop (𝓝 0) := by
    have := (t1.rpow_const (p := (3/4:ℝ)) (Or.inr (by norm_num))).const_mul (D*‖h‖^2)
    simpa using this
  have h9 := ge_of_tendsto t2 (b := En c Ω h) (by
    filter_upwards [t1.eventually (ge_mem_nhds (show 0 < min r0 1 by positivity))] with n hn' using key n hn')
  linarith

/-- `A` is positive definite -/
theorem posA {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hL : LipDom Ω) (hn : Ω.Nonempty)
    {c : ℝ} (hc : c < 0) {A : Mat} {b : V} {e : ℝ} (hA : Aᵀ = A) (hK : ∀ x ∈ Ω, TT c (chi Ω) x + quad A b e x = 0) :
    A.PosDef := by
  have hvf := WholeV4.finiteVol hb
  let r := 1 + volume.real Ω
  have h0 : 0 ≤ volume.real Ω := measureReal_nonneg
  have hr : 0 < r := by positivity
  have hv : volume (res 0 r Ω) ≤ 2 := by
    rw [res_vol 0 hr, ← ENNReal.ofReal_toReal hvf, ← ENNReal.ofReal_mul (by positivity)]
    have : (r^3)⁻¹*(volume Ω).toReal ≤ 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      change volume.real Ω ≤ _
      have : r ≤ r^3 := le_self_pow₀ (by simp only [r]; linarith) (by norm_num)
      simp only [r] at *; linarith
    exact (ENNReal.ofReal_le_ofReal this).trans (by norm_num)
  refine posA_two (res_open 0 hr ho) (res_bdd 0 hr hb) (res_lip 0 hr hL) (res_ne 0 hr hn) hv hc
    (b := r⁻¹ • (b + A *ᵥ 0 + 0 ᵥ* A)) (e := (r^2)⁻¹ * quad A b e 0) hA fun y hy => ?_
  have h1 := hK _ hy
  rw [TT_kap hc.ne] at h1 ⊢
  rw [quad_res A b e 0 r hr y, res_conv 0 hr Ω (inv_ne_zero hr.ne') (kap_hom _ hr) y,
    show (r⁻¹*r^3)⁻¹ = (r^2)⁻¹ by field_simp, ← mul_add, h1, mul_zero]

end OpenRange
