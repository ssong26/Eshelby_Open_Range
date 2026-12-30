import PosA

/-! Lemma 5.1, part 3: the matched ellipsoid exists. Its shape minimises `Φ(G) + tr(AG)`. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

theorem pd_low {A : Mat} (hA : A.PosDef) : ∃ α, 0 < α ∧ ∀ x : V, α*(R x)^2 ≤ x ⬝ᵥ (A *ᵥ x) := by
  obtain ⟨c, hc, h⟩ := hs_lower hA
  refine ⟨c^2, by positivity, fun x => ?_⟩
  have h1 : (hs A x)^2 = x ⬝ᵥ (A *ᵥ x) := by
    unfold hs; exact Real.sq_sqrt (by simpa using hA.posSemidef.dotProduct_mulVec_nonneg x)
  rw [← h1, ← mul_pow]
  have := R_nonneg x
  exact pow_le_pow_left₀ (by positivity) (h x) 2

theorem hs_sq {G : Mat} (hG : G.PosDef) (x : V) : (hs G x)^2 = x ⬝ᵥ (G *ᵥ x) := by
  unfold hs; exact Real.sq_sqrt (by simpa using hG.posSemidef.dotProduct_mulVec_nonneg x)

theorem pd_of {G : Mat} (hs : Gᵀ = G) {ε : ℝ} (hε : 0 < ε) (h : ∀ x : V, ε*(R x)^2 ≤ x ⬝ᵥ (G *ᵥ x)) : G.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (by unfold Matrix.IsHermitian; rw [conjTranspose_eq_transpose_of_trivial, hs]) fun x hx => ?_
  rw [star_trivial]
  have := Pole.rpos hx
  exact lt_of_lt_of_le (by positivity) (h x)

/-- the trace is controlled by `tr(AG)` -/
theorem ip_low {A : Mat} {α : ℝ} (hα : ∀ x : V, α*(R x)^2 ≤ x ⬝ᵥ (A *ᵥ x)) {G : Mat} (hG : G.PosDef) : α*G.trace ≤ ip A G := by
  obtain ⟨B, -, hB, -, -, -⟩ := factor hG
  have h1 : ip A G = ∑ i, (B *ᵥ Pi.single i 1) ⬝ᵥ (A *ᵥ (B *ᵥ Pi.single i 1)) := by
    rw [hB]
    simp only [ip, Matrix.mul_apply, transpose_apply, dotProduct, mulVec, Fin.sum_univ_three, Pi.single_apply]
    simp; ring
  have h2 : G.trace = ∑ i, (R (B *ᵥ Pi.single i 1))^2 := by
    rw [hB]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, transpose_apply, R_sq, mulVec, dotProduct, Fin.sum_univ_three, Pi.single_apply]
    simp; ring
  rw [h1, h2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => hα _

theorem ent_tr {G : Mat} (hG : G.PosDef) (i j : Fin 3) : |G i j| ≤ G.trace := by
  have hs : ∀ i j, G j i = G i j := fun i j => by
    have := congrFun (congrFun hG.isHermitian i) j
    simpa [conjTranspose_apply] using this
  have h : ∀ x : V, 0 ≤ x ⬝ᵥ (G *ᵥ x) := fun x => by simpa using hG.posSemidef.dotProduct_mulVec_nonneg x
  have h1 := h ![1,0,0]; have h2 := h ![0,1,0]; have h3 := h ![0,0,1]
  have h4 := h ![1,1,0]; have h5 := h ![1,0,1]; have h6 := h ![0,1,1]
  have h7 := h ![1,-1,0]; have h8 := h ![1,0,-1]; have h9 := h ![0,1,-1]
  simp [dotProduct, mulVec, Fin.sum_univ_three] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  have := hs 0 1; have := hs 0 2; have := hs 1 2
  rw [abs_le, Matrix.trace_fin_three]
  fin_cases i <;> fin_cases j <;> simp <;> constructor <;> linarith

/-- upper expansion of `Φ` at any point -/
theorem Phi_up {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) (X : Mat) : ∃ C τ, 0 < τ ∧ ∀ t, |t| < τ →
    (G + t • X).PosDef → Phi δ (G + t • X) ≤
      Phi δ G - t*(1/2 * (∫ o : V, wt δ o * (qf X o/(hs G o)^3))) + t^2*C := by
  obtain ⟨m, hm⟩ := ent X
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  obtain ⟨c, hc, hlo⟩ := hs_lower hG
  have i1 := Phi_int hδ hG
  have i2 := (pairP hδ hG X).1
  have hq : ∀ o : V, |qf X o| ≤ 3*m/c^2*(hs G o)^2 := fun o => by
    refine (qf_bound hm _).trans ?_
    have h1 : (c*R o)^2 ≤ (hs G o)^2 := by have := hlo o; have := R_nonneg o; gcongr
    calc 3*m*(R o)^2 = 3*m/c^2*(c*R o)^2 := by field_simp
      _ ≤ _ := by gcongr
  let M := 3*m/c^2
  have hM0 : 0 ≤ M := by positivity
  have i3 : Integrable fun o : V => wt δ o * ((qf X o)^2/(hs G o)^5) := by
    refine hs_int hδ hG (C := M^2) (((qf_cont X).measurable.pow_const 2).div ((hs_meas _).pow_const 5)) fun o => ?_
    have h0 : 0 ≤ hs G o := Real.sqrt_nonneg _
    rw [abs_of_nonneg (by positivity)]
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_le_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (abs_nonneg _) (hq o) 2
      rw [sq_abs] at this
      exact this.trans (le_of_eq (by simp only [M]; field_simp))
  refine ⟨∫ o : V, wt δ o * ((qf X o)^2/(hs G o)^5), 1/(2*(M+1)), by positivity, fun t ht hpd => ?_⟩
  have i4 := Phi_int hδ hpd
  have h2 : Phi δ (G + t • X) ≤ ∫ o : V, (wt δ o * (1/hs G o) - t*(1/2)*(wt δ o * (qf X o/(hs G o)^3)) +
      t^2*(wt δ o * ((qf X o)^2/(hs G o)^5))) := by
    refine integral_mono_ae i4 (int3 i1 i2 i3 (t*(1/2)) (t^2)).1 ?_
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    have h2 : 0 < hs G o := hs_pos hG ho
    have h3 : |t * qf X o| ≤ 1/2*(hs G o)^2 := by
      rw [abs_mul]
      calc |t| * |qf X o| ≤ 1/(2*(M+1))*(M*(hs G o)^2) := by
            have := hq o; gcongr
        _ = (M/(M+1))*(1/2*(hs G o)^2) := by field_simp
        _ ≤ 1*(1/2*(hs G o)^2) := by
            gcongr; rw [div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    have := exp_up h2 h3
    have e : hs (G + t • X) o = Real.sqrt ((hs G o)^2 + t * qf X o) := by
      rw [hs_sq hG]; unfold hs
      rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
    rw [e]
    refine (mul_le_mul_of_nonneg_left this (wt_nonneg hδ o)).trans (le_of_eq ?_)
    field_simp
  rw [(int3 i1 i2 i3 (t*(1/2)) (t^2)).2, mul_assoc t] at h2
  exact h2

theorem Phi_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (G : Mat) : 0 ≤ Phi δ G :=
  integral_nonneg fun o => mul_nonneg (wt_nonneg hδ o) (one_div_nonneg.mpr (Real.sqrt_nonneg _))

set_option maxHeartbeats 3200000 in
/-- a nearly degenerate matrix is not optimal -/
theorem drop {δ : ℝ} (hδ : 0 ≤ δ) {G : Mat} (hG : G.PosDef) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) (hε1 : ε ≤ 1/2)
    (hGL : ∀ x : V, x ⬝ᵥ (G *ᵥ x) ≤ L*(R x)^2) {v : V} (hv : v ⬝ᵥ (G *ᵥ v) < 2*ε*(R v)^2) :
    Phi δ (G + ε • 1) + Real.exp (-1)*Real.sqrt ε/(200*L) ≤ Phi δ G := by
  obtain ⟨X⟩ := axes hG (H := G⁻¹) (nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG.det_pos.ne'))
  have he := Real.exp_pos (-1)
  have hUU : ∀ w : V, X.Uᵀ *ᵥ (X.U *ᵥ w) = w := fun w => by rw [mulVec_mulVec, X.left, one_mulVec]
  have hform : ∀ o : V, o ⬝ᵥ (G *ᵥ o) = ∑ j, X.l j * ((X.Uᵀ *ᵥ o) j)^2 := fun o => by
    nth_rewrite 1 [X.eqG]; exact U_dot _ _
  have hUR : ∀ o : V, (R o)^2 = ∑ j, ((X.Uᵀ *ᵥ o) j)^2 := fun o => X.R_eq o
  -- a small eigenvalue
  obtain ⟨i, hi⟩ : ∃ i, X.l i ≤ 2*ε := by
    by_contra hh
    push Not at hh
    rw [hform, hUR, Finset.mul_sum] at hv
    exact absurd hv (not_lt.mpr (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hh j).le (sq_nonneg _)))
  have hlL : ∀ j, X.l j ≤ L := fun j => by
    have h1 := hGL (X.U *ᵥ Pi.single j 1)
    rw [hform, hUR, hUU] at h1
    simpa [Pi.single_apply] using h1
  let w := Real.sqrt (ε/(2*L))
  have hw : 0 < w := Real.sqrt_pos.mpr (by positivity)
  have hw2 : w^2 = ε/(2*L) := Real.sq_sqrt (by positivity)
  let I : Fin 3 → Set ℝ := fun j => if j = i then Icc (1/4) (1/2) else Icc (-w) w
  let S : Set V := (fun o : V => X.Uᵀ *ᵥ o) ⁻¹' (Set.pi univ I)
  have hIm : MeasurableSet (Set.pi univ I) := MeasurableSet.univ_pi fun j => by
    simp only [I]; split_ifs <;> exact measurableSet_Icc
  have hcU : Continuous fun o : V => X.Uᵀ *ᵥ o := by unfold mulVec dotProduct; fun_prop
  have hSm : MeasurableSet S := hcU.measurable hIm
  have hdU : |(X.Uᵀ).det| = 1 := by
    have := congrArg det X.left
    rw [det_mul, det_transpose, det_one] at this
    have h2 : |X.U.det| * |X.U.det| = 1 := by rw [← abs_mul, this, abs_one]
    rw [det_transpose]; nlinarith [abs_nonneg X.U.det]
  have hSv : volume S = ENNReal.ofReal (ε/(2*L)) := by
    have h1 : volume S = ENNReal.ofReal |((X.Uᵀ).det)⁻¹| * volume (Set.pi univ I) :=
      vol_pre (by intro h; rw [h, abs_zero] at hdU; norm_num at hdU) hIm
    rw [h1, abs_inv, hdU, inv_one, ENNReal.ofReal_one, one_mul, volume_pi_pi, Fin.prod_univ_three, ← hw2]
    have a1 : volume (Icc (1/4:ℝ) (1/2)) = ENNReal.ofReal (1/4) := by rw [Real.volume_Icc]; norm_num
    have a2 : volume (Icc (-w) w) = ENNReal.ofReal (2*w) := by rw [Real.volume_Icc]; congr 1; ring
    have a3 : ENNReal.ofReal (w^2) = ENNReal.ofReal (1/4)*ENNReal.ofReal (2*w)*ENNReal.ofReal (2*w) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
    have hI : ∀ j, volume (I j) = if j = i then ENNReal.ofReal (1/4) else ENNReal.ofReal (2*w) := fun j => by
      simp only [I]; split_ifs
      · exact a1
      · exact a2
    rw [a3, hI, hI, hI]
    have h : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases h with h | h | h <;> subst h <;> simp <;> ring
  have hSf : volume S ≠ ⊤ := by rw [hSv]; exact ENNReal.ofReal_ne_top
  have hrε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hpd2 : (G + ε • (1:Mat)).PosDef := hG.add_posSemidef (PosSemidef.one.smul hε.le)
  have i1 := Phi_int hδ hG
  have i2 := Phi_int hδ hpd2
  have h2 : ∀ o : V, o ≠ 0 → 0 < hs G o ∧ hs G o ≤ hs (G + ε • (1:Mat)) o ∧ (hs (G + ε • (1:Mat)) o)^2 = (hs G o)^2 + ε*(R o)^2 := fun o ho => by
    have e : (hs (G + ε • (1:Mat)) o)^2 = (hs G o)^2 + ε*(R o)^2 := by
      rw [hs_sq hpd2, hs_sq hG, add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, dot_self_R, smul_eq_mul]
    refine ⟨hs_pos hG ho, ?_, e⟩
    apply le_of_sq_le_sq _ (hs_pos hpd2 ho).le
    rw [e]; have : 0 ≤ ε*(R o)^2 := by positivity
    linarith
  -- pointwise gain on `S`
  have hS1 : ∀ o ∈ S, Real.exp (-1)*(1/(100*Real.sqrt ε)) ≤ wt δ o * (1/hs G o) - wt δ o * (1/hs (G + ε • (1:Mat)) o) := by
    intro o ho
    have hz : ∀ j, (X.Uᵀ *ᵥ o) j ∈ I j := fun j => ho j trivial
    have zi : 1/4 ≤ (X.Uᵀ *ᵥ o) i ∧ (X.Uᵀ *ᵥ o) i ≤ 1/2 := by have := hz i; simpa [I] using this
    have zj : ∀ j, j ≠ i → ((X.Uᵀ *ᵥ o) j)^2 ≤ ε/(2*L) := fun j hj => by
      have := hz j; simp only [I, if_neg hj] at this
      rw [← hw2, ← sq_abs]; have h3 : |(X.Uᵀ *ᵥ o) j| ≤ w := abs_le.mpr this
      gcongr
    have hεL : L*(ε/(2*L)) = ε/2 := by field_simp
    have hεL2 : ε/(2*L) ≤ 1/4 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    have gi : X.l i*((X.Uᵀ *ᵥ o) i)^2 ≤ ε/2 := by
      calc _ ≤ 2*ε*(1/2)^2 := by have := X.pos i; have := zi.1; have := zi.2; gcongr
        _ = _ := by ring
    have gj : ∀ j, j ≠ i → X.l j*((X.Uᵀ *ᵥ o) j)^2 ≤ ε/2 := fun j hj => by
      rw [← hεL]; exact mul_le_mul (hlL j) (zj j hj) (sq_nonneg _) (by positivity)
    have g1 : (hs G o)^2 ≤ 3/2*ε := by
      rw [hs_sq hG, hform, Fin.sum_univ_three]
      have : ∀ j, X.l j*((X.Uᵀ *ᵥ o) j)^2 ≤ ε/2 := fun j => by
        by_cases hj : j = i
        · rw [hj]; exact gi
        · exact gj j hj
      linarith [this 0, this 1, this 2]
    have r1 : 1/16 ≤ (R o)^2 := by
      rw [hUR]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j => ((X.Uᵀ *ᵥ o) j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      nlinarith [zi.1]
    have r2 : (R o)^2 ≤ 1 := by
      rw [hUR, Fin.sum_univ_three]
      have : ∀ j, ((X.Uᵀ *ᵥ o) j)^2 ≤ 1/4 := fun j => by
        by_cases hj : j = i
        · rw [hj]; nlinarith [zi.1, zi.2]
        · exact (zj j hj).trans hεL2
      linarith [this 0, this 1, this 2]
    have ho0 : o ≠ 0 := by rintro rfl; rw [R_zero] at r1; norm_num at r1
    obtain ⟨p1, p2, p3⟩ := h2 o ho0
    set g := hs G o
    set g' := hs (G + ε • (1:Mat)) o
    have p1' : 0 < g' := p1.trans_le p2
    have w1 : Real.exp (-1) ≤ wt δ o := by
      have a1 : Real.exp (-1) ≤ Ga 1 o := by
        unfold Ga; apply Real.exp_le_exp.mpr; rw [sq_eq]; linarith
      have : 0 ≤ 2*δ*(o 2)^2 := by positivity
      have := Ga_pos 1 o
      unfold wt; nlinarith
    -- `g' ≥ 1.02 g`
    have q1 : 51/50*g ≤ g' := by
      apply le_of_sq_le_sq _ p1'.le
      rw [p3, mul_pow]; nlinarith
    have q2 : g ≤ 5/4*Real.sqrt ε := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt hε.le]; linarith
    have q3 : 1/g' ≤ 50/51*(1/g) := by
      rw [div_le_iff₀ p1']
      calc (1:ℝ) = 50/51*(1/g)*(51/50*g) := by field_simp
        _ ≤ _ := by gcongr
    have q4 : 1/(100*Real.sqrt ε) ≤ 1/g - 1/g' := by
      have : 4/5*(1/Real.sqrt ε) ≤ 1/g := by
        rw [le_div_iff₀ p1]
        calc 4/5*(1/Real.sqrt ε)*g ≤ 4/5*(1/Real.sqrt ε)*(5/4*Real.sqrt ε) := by gcongr
          _ = 1 := by field_simp
      have e5 : 1/(100*Real.sqrt ε) = 1/100*(1/Real.sqrt ε) := by field_simp
      have : 0 < 1/Real.sqrt ε := by positivity
      rw [e5]; linarith
    rw [← mul_sub]
    exact mul_le_mul w1 q4 (by positivity) (wt_nonneg hδ o)
  have h0 : ∀ᵐ o : V, 0 ≤ wt δ o * (1/hs G o) - wt δ o * (1/hs (G + ε • (1:Mat)) o) := by
    filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    obtain ⟨p1, p2, -⟩ := h2 o ho
    rw [← mul_sub]
    exact mul_nonneg (wt_nonneg hδ o) (sub_nonneg.mpr (one_div_le_one_div_of_le p1 p2))
  have key : Real.exp (-1)*Real.sqrt ε/(200*L) ≤ Phi δ G - Phi δ (G + ε • (1:Mat)) := by
    calc Real.exp (-1)*Real.sqrt ε/(200*L) = ε/(2*L)*(Real.exp (-1)*(1/(100*Real.sqrt ε))) := by
          nth_rewrite 2 [← Real.mul_self_sqrt hε.le]; field_simp; norm_num
      _ = volume.real S*(Real.exp (-1)*(1/(100*Real.sqrt ε))) := by
          rw [Measure.real, hSv, ENNReal.toReal_ofReal (by positivity)]
      _ = ∫ o in S, Real.exp (-1)*(1/(100*Real.sqrt ε)) := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ o in S, (wt δ o * (1/hs G o) - wt δ o * (1/hs (G + ε • (1:Mat)) o)) :=
          setIntegral_mono_on (integrableOn_const hSf) (i1.sub i2).integrableOn hSm hS1
      _ ≤ ∫ o, (wt δ o * (1/hs G o) - wt δ o * (1/hs (G + ε • (1:Mat)) o)) :=
          setIntegral_le_integral (i1.sub i2) h0
      _ = _ := integral_sub i1 i2
  linarith

/-- the admissible shapes -/
def KE (A : Mat) (ε J0 : ℝ) : Set Mat := {G | Gᵀ = G ∧ (∀ x : V, ε*(R x)^2 ≤ x ⬝ᵥ (G *ᵥ x)) ∧ ip A G ≤ J0}

theorem KE_cpt {A : Mat} (hA : A.PosDef) {ε : ℝ} (hε : 0 < ε) (J0 : ℝ) : IsCompact (KE A ε J0) := by
  obtain ⟨α, hα, hαA⟩ := pd_low hA
  have h1 : IsCompact {Y : Mat | ∀ i j, Y i j ∈ Icc (-(J0/α)) (J0/α)} := by
    have : {Y : Mat | ∀ i j, Y i j ∈ Icc (-(J0/α)) (J0/α)} = Set.pi univ fun _ : Fin 3 => Set.pi univ fun _ : Fin 3 => Icc (-(J0/α)) (J0/α) := by
      ext Y; exact ⟨fun h i _ j _ => h i j, fun h i j => h i trivial j trivial⟩
    rw [this]
    exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine h1.of_isClosed_subset ?_ fun G hG i j => abs_le.mp ?_
  · have h2 : KE A ε J0 = {G : Mat | Gᵀ = G} ∩ ((⋂ x : V, {G : Mat | ε*(R x)^2 ≤ x ⬝ᵥ (G *ᵥ x)}) ∩ {G | ip A G ≤ J0}) := by
      ext G; simp [KE]
    rw [h2]
    refine (isClosed_eq (by fun_prop) continuous_id).inter ((isClosed_iInter fun x => ?_).inter (isClosed_le (ip_cont A) continuous_const))
    exact isClosed_le continuous_const (qf_contY x)
  · have hpd := pd_of hG.1 hε hG.2.1
    refine (ent_tr hpd i j).trans ?_
    rw [le_div_iff₀ hα]; linarith [ip_low hαA hpd, hG.2.2]

theorem KE_cont {δ : ℝ} (hδ : 0 ≤ δ) {A : Mat} {ε : ℝ} (hε : 0 < ε) (J0 : ℝ) : ContinuousOn (Phi δ) (KE A ε J0) := by
  have h1 : (ε • (1:Mat)).PosDef := PosDef.one.smul hε
  have hb := Phi_int hδ h1
  unfold Phi
  refine continuousOn_of_dominated (bound := fun o : V => wt δ o * (1/hs (ε • (1:Mat)) o)) (fun G hG => ?_) (fun G hG => ?_) hb ?_
  · exact (Phi_int hδ (pd_of hG.1 hε hG.2.1)).aestronglyMeasurable
  · filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (wt_nonneg hδ o),
      abs_of_nonneg (show 0 ≤ 1/hs G o from one_div_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (wt_nonneg hδ o)
    refine one_div_le_one_div_of_le (hs_pos h1 ho) (Real.sqrt_le_sqrt ?_)
    rw [smul_mulVec, one_mulVec, dotProduct_smul, dot_self_R, smul_eq_mul]; exact hG.2.1 o
  · filter_upwards [(volume : Measure V).ae_ne 0] with o ho
    refine continuousOn_const.mul (continuousOn_const.div ?_ fun G hG => (hs_pos (pd_of hG.1 hε hG.2.1) ho).ne')
    exact (Real.continuous_sqrt.comp (qf_contY o)).continuousOn

/-- the minimiser solves `A = ½ ∫ wt o⊗o/hs³` -/
theorem shape {δ : ℝ} (hδ : 0 ≤ δ) {A : Mat} (hA : A.PosDef) : ∃ G : Mat, G.PosDef ∧
    ∀ x : V, x ⬝ᵥ (A *ᵥ x) = 1/2 * ∫ o : V, wt δ o * ((o ⬝ᵥ x)^2/(hs G o)^3) := by
  obtain ⟨α, hα, hαA⟩ := pd_low hA
  let J := fun G => Phi δ G + ip A G
  let J0 := J 1
  have ip1 : 0 ≤ ip A 1 := by
    have := ip_low hαA PosDef.one
    have : (0:ℝ) ≤ α*(1:Mat).trace := by simp [Matrix.trace]; positivity
    linarith
  have hJ0 : 0 ≤ J0 := add_nonneg (Phi_nonneg hδ _) ip1
  let L := 3*(J0/α) + 1
  have hL : 1 ≤ L := by simp only [L]; have : 0 ≤ J0/α := by positivity
                        linarith
  let T := ip A 1 + 1
  have hT : 0 < T := by positivity
  let s := min (1/2) (Real.exp (-1)/(400*L*T))
  have he := Real.exp_pos (-1)
  have hs0 : 0 < s := lt_min (by norm_num) (by positivity)
  let ε := s^2
  have hε : 0 < ε := by positivity
  have hsq : Real.sqrt ε = s := Real.sqrt_sq hs0.le
  have hε1 : ε ≤ 1/2 := by
    have : s ≤ 1/2 := min_le_left _ _
    simp only [ε]; nlinarith
  have hgain : ε*ip A 1 < Real.exp (-1)*Real.sqrt ε/(200*L) := by
    rw [hsq]
    have h1 : s*(400*L*T) ≤ Real.exp (-1) := by
      have : s ≤ Real.exp (-1)/(400*L*T) := min_le_right _ _
      rwa [le_div_iff₀ (by positivity)] at this
    rw [lt_div_iff₀ (by positivity)]
    calc ε*ip A 1*(200*L) ≤ ε*T*(200*L) := by gcongr; simp only [T]; linarith
      _ = 1/2*(s*(s*(400*L*T))) := by simp only [ε]; ring
      _ ≤ 1/2*(s*Real.exp (-1)) := by gcongr
      _ < _ := by have : 0 < s*Real.exp (-1) := by positivity
                  linarith
  have h1K : (1:Mat) ∈ KE A ε J0 := by
    refine ⟨transpose_one, fun x => ?_, ?_⟩
    · rw [one_mulVec, dot_self_R]; nlinarith [sq_nonneg (R x)]
    · change _ ≤ Phi δ 1 + ip A 1; linarith [Phi_nonneg hδ (1:Mat)]
  obtain ⟨G, hG, hmin⟩ := (KE_cpt hA hε J0).exists_isMinOn ⟨1, h1K⟩ ((KE_cont hδ hε J0).add (ip_cont A).continuousOn)
  have hmin' : ∀ G' ∈ KE A ε J0, J G ≤ J G' := fun G' h => hmin h
  have hpd := pd_of hG.1 hε hG.2.1
  have hGL : ∀ x : V, x ⬝ᵥ (G *ᵥ x) ≤ L*(R x)^2 := by
    intro x
    have h1 : ∀ i j, |G i j| ≤ J0/α := fun i j => by
      refine (ent_tr hpd i j).trans ?_
      rw [le_div_iff₀ hα]; linarith [ip_low hαA hpd, hG.2.2]
    refine (le_abs_self _).trans ((qf_bound h1 x).trans ?_)
    gcongr; simp only [L]; linarith
  -- strict interior
  have hin : ∀ x : V, 2*ε*(R x)^2 ≤ x ⬝ᵥ (G *ᵥ x) := by
    by_contra hh
    push Not at hh
    obtain ⟨v, hv⟩ := hh
    have h1 := drop hδ hpd hL hε hε1 hGL hv
    have h2 : J (G + ε • 1) < J G := by
      simp only [J]; rw [ip_add, ip_smul]; linarith
    have h3 : J G ≤ J0 := hmin' 1 h1K
    refine absurd (hmin' (G + ε • 1) ⟨?_, fun x => ?_, ?_⟩) (not_le.mpr h2)
    · rw [transpose_add, hG.1, transpose_smul, transpose_one]
    · rw [add_mulVec, dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, dot_self_R, smul_eq_mul]
      have := hG.2.1 x; have : 0 ≤ ε*(R x)^2 := by positivity
      linarith
    · have := Phi_nonneg hδ (G + ε • (1:Mat))
      change Phi δ _ + ip A _ < _ at h2
      linarith
  refine ⟨G, hpd, fun x => ?_⟩
  let X := vecMulVec x x
  have hX : Xᵀ = X := by ext i j; simp [X, vecMulVec_apply, mul_comm]
  obtain ⟨C, τ, hτ, hup⟩ := Phi_up hδ hpd X
  obtain ⟨m, hm⟩ := ent X
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0 0)
  have hL := small_L (L := ip A X - 1/2*∫ o : V, wt δ o * (qf X o/(hs G o)^3)) (C := C)
    (τ := min τ (ε/(3*m+1))) (lt_min hτ (by positivity)) (fun t ht => by
      have t1 := ht.trans_le (min_le_left _ _)
      have t2 := ht.trans_le (min_le_right _ _)
      have hlow : ∀ y : V, ε*(R y)^2 ≤ y ⬝ᵥ ((G + t • X) *ᵥ y) := by
        intro y
        have q1 := qf_bound hm y
        have q2 : |t * qf X y| ≤ ε*(R y)^2 := by
          rw [abs_mul]
          calc _ ≤ ε/(3*m+1)*(3*m*(R y)^2) := by gcongr
            _ = ε*(R y)^2*(3*m/(3*m+1)) := by ring
            _ ≤ ε*(R y)^2*1 := by gcongr; rw [div_le_one (by positivity)]; linarith
            _ = _ := mul_one _
        have q3 : y ⬝ᵥ ((G + t • X) *ᵥ y) = y ⬝ᵥ (G *ᵥ y) + t * qf X y := by
          rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, smul_eq_mul]; rfl
        rw [q3]; linarith [hin y, (abs_le.mp q2).1]
      have hsym : (G + t • X)ᵀ = G + t • X := by rw [transpose_add, transpose_smul, hG.1, hX]
      have hpd' := pd_of hsym hε hlow
      have a2 := hup t t1 hpd'
      have a3 : J G ≤ J (G + t • X) := by
        by_cases hc : ip A (G + t • X) ≤ J0
        · exact hmin' _ ⟨hsym, hlow, hc⟩
        · have b1 : J G ≤ J0 := hmin' 1 h1K
          have b2 := Phi_nonneg hδ (G + t • X)
          have b3 := not_le.mp hc
          simp only [J] at b1 ⊢; linarith
      simp only [J] at a3
      rw [ip_add, ip_smul] at a3
      linarith)
  simp only [X, ip_vv, qf_vv] at hL
  linarith

theorem TT_pos {Ω : Set V} (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hn : Ω.Nonempty) {c : ℝ} (hc : c < 0) (x : V) :
    0 < TT c (chi Ω) x := by
  have hδ : 0 ≤ -1/(2*c) := div_nonneg_of_nonpos (by norm_num) (by linarith)
  rw [TT_kap hc.ne, conv_set ho.measurableSet]
  have hp := Real.pi_pos
  have pos : ∀ z : V, z ≠ 0 → 0 < kap (-1/(2*c)) z := fun z hz => by
    have h := Pole.rpos hz
    have h2 : (z 2)^2 ≤ (R z)^2 := by rw [← sq_abs (z 2)]; gcongr; exact coord_le_R z 2
    have h3 : (z 2)^2/(R z)^2 ≤ 1 := by rw [div_le_one (by positivity)]; exact h2
    unfold kap
    have : 0 ≤ -1/(2*c)*(1 - (z 2)^2/(R z)^2) := mul_nonneg hδ (by linarith)
    positivity
  have nn : ∀ z : V, 0 ≤ kap (-1/(2*c)) z := fun z => by
    rcases eq_or_ne z 0 with rfl | hz
    · unfold kap; simp [R_zero]
    · exact (pos z hz).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun y => nn _) (kap_set ho.measurableSet hb x)]
  have hO : IsOpen (Ω \ {x}) := ho.sdiff isClosed_singleton
  have h1 : 0 < volume (Ω \ {x}) := by
    rw [measure_sdiff_null (measure_singleton _)]; exact ho.measure_pos volume hn
  refine h1.trans_le (measure_mono fun y hy => ⟨?_, hy.1⟩)
  exact (pos (x - y) (sub_ne_zero.mpr fun h => hy.2 h.symm)).ne'

end OpenRange
