import Energy

/-! Linear changes of variables, rotations, Gaussian moments, slices of the ball. -/

open MeasureTheory Filter Set Matrix
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange
open Pole (R conv Density Off line)

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ

theorem mat_int {A : Mat} (hA : A.det ≠ 0) (f : V → ℝ) : ∫ v : V, f (A *ᵥ v) = |A.det|⁻¹ * ∫ y, f y := by
  have hm := Real.map_matrix_volume_pi_eq_smul_volume_pi hA
  have hu := isUnit_iff_ne_zero.mpr hA
  let e : V ≃ₜ V :=
    { toFun := fun v => A *ᵥ v
      invFun := fun v => A⁻¹ *ᵥ v
      left_inv := fun v => by simp only [mulVec_mulVec, nonsing_inv_mul A hu, one_mulVec]
      right_inv := fun v => by simp only [mulVec_mulVec, mul_nonsing_inv A hu, one_mulVec]
      continuous_toFun := by unfold mulVec dotProduct; fun_prop
      continuous_invFun := by unfold mulVec dotProduct; fun_prop }
  have h1 : ∫ y, f y ∂(Measure.map (Matrix.toLin' A) volume) = ∫ v, f (A *ᵥ v) := by
    have := e.measurableEmbedding.integral_map (μ := (volume : Measure V)) f
    have h2 : (e : V → V) = Matrix.toLin' A := by
      ext1 v; change A *ᵥ v = _; rw [Matrix.toLin'_apply]
    rw [h2] at this
    rw [this]; simp only [Matrix.toLin'_apply]
  rw [← h1, hm, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul]

theorem orth_det {O : Mat} (hO : Oᵀ * O = 1) : |O.det| = 1 := by
  have h1 := congrArg Matrix.det hO
  rw [det_mul, det_transpose, det_one] at h1
  exact (abs_eq_abs.mpr (mul_self_eq_mul_self_iff.mp (by rw [h1, one_mul]) : O.det = 1 ∨ O.det = -1)).trans abs_one

theorem orth_sq {O : Mat} (hO : Oᵀ * O = 1) (z : V) : sq (O *ᵥ z) = sq z := by
  have h : (O *ᵥ z) ⬝ᵥ (O *ᵥ z) = z ⬝ᵥ z := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
  have e : ∀ z : V, sq z = z ⬝ᵥ z := fun z => by simp [sq, dotProduct, pow_two]
  rw [e, e, h]

/-- a rotation (or reflection) taking `e₃` to a given unit vector -/
theorem exists_orth {u : V} (hu : sq u = 1) : ∃ O : Mat, Oᵀ * O = 1 ∧ O *ᵥ ez = u := by
  have hs : u 0^2 + u 1^2 + u 2^2 = 1 := by rw [← hu]; simp [sq, Fin.sum_univ_three]
  by_cases h : u 2 = 1
  · refine ⟨1, by simp, ?_⟩
    have h0 : u 0 = 0 := by rw [h] at hs; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have h1 : u 1 = 0 := by rw [h] at hs; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    rw [one_mulVec]; ext j; fin_cases j <;> simp [ez, h, h0, h1]
  · have hd : 1 - u 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    refine ⟨!![1 - u 0^2/(1-u 2), -(u 0*u 1)/(1-u 2), u 0;
      -(u 0*u 1)/(1-u 2), 1 - u 1^2/(1-u 2), u 1; u 0, u 1, u 2], ?_, ?_⟩
    · have h2 : u 2^2 = 1 - u 0^2 - u 1^2 := by linarith
      have h3 : u 0^2 + u 1^2 = (1-u 2)*(1+u 2) := by nlinarith
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp <;>
        first
        | linear_combination (0:ℝ)
        | linear_combination (u 0^2)*h3
        | linear_combination (u 1^2)*h3
        | linear_combination (u 0*u 1)*h3
        | linear_combination (u 0)*h3
        | linear_combination (u 1)*h3
        | linear_combination (-u 0)*h3
        | linear_combination (-u 1)*h3
        | linear_combination hs
    · ext j; fin_cases j <;> simp [ez, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-! ### Gaussian moments -/
def GI : ℝ := ∫ z : V, Ga 1 z
theorem GI_pos : 0 < GI := by unfold GI; rw [(Ga_int one_ne_zero).2]; have := Real.pi_pos; positivity
theorem GI_sq : GI = Real.pi * Real.sqrt Real.pi := by
  unfold GI; rw [(Ga_int one_ne_zero).2]; simp
  have := Real.sq_sqrt Real.pi_pos.le
  calc (Real.sqrt Real.pi)^3 = (Real.sqrt Real.pi)^2 * Real.sqrt Real.pi := by ring
    _ = _ := by rw [this]

theorem coord_sq_le (z : V) (i : Fin 3) : (z i)^2 ≤ sq z :=
  Finset.single_le_sum (f := fun j => (z j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem sq_Ga (z : V) : sq z * Ga 1 z ≤ 2 * Ga (1/2) z := by
  have h1 := Real.add_one_le_exp (3/4*(sq z))
  have h2 : Real.exp (3/4*(sq z)) * Ga 1 z = Ga (1/2) z := by
    unfold Ga; rw [← Real.exp_add]; congr 1; ring
  have g := Ga_pos 1 z
  have := Real.exp_pos (3/4*(sq z))
  calc sq z * Ga 1 z ≤ (2*Real.exp (3/4*(sq z)))*Ga 1 z :=
        mul_le_mul_of_nonneg_right (by linarith) g.le
    _ = _ := by rw [mul_assoc, h2]

theorem Ga_half (z : V) : Ga 1 z ≤ Ga (1/2) z := by
  unfold Ga; apply Real.exp_le_exp.mpr; have := sq_nonneg' z; nlinarith

theorem moment2 (i j : Fin 3) : Integrable (fun z : V => z i * z j * Ga 1 z) ∧
    ∫ z : V, z i * z j * Ga 1 z = if i = j then GI/2 else 0 := by
  have hc := (Ga_smooth 1).continuous
  have i0 := (Ga_int (t := 1) one_ne_zero).1
  have ih := (Ga_int (t := 1/2) (by norm_num)).1
  have i2 : ∀ i j : Fin 3, Integrable (fun z : V => z i * z j * Ga 1 z) := by
    intro i j
    refine Integrable.mono' (ih.const_mul 2)
      (by fun_prop : Continuous fun z : V => z i * z j * Ga 1 z).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have g := Ga_pos 1 z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos g]
    refine le_trans ?_ (sq_Ga z)
    gcongr
    have a := coord_sq_le z i; have b := coord_sq_le z j
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z i + z j), sq_nonneg (z i - z j)]
  have i1 : ∀ i : Fin 3, Integrable (fun z : V => z i * Ga 1 z) := by
    intro i
    refine Integrable.mono' (i0.add (ih.const_mul 2))
      (by fun_prop : Continuous fun z : V => z i * Ga 1 z).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have g := Ga_pos 1 z
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos g]
    change _ ≤ Ga 1 z + 2 * Ga (1/2) z
    have h1 : |z i| ≤ 1 + sq z := by
      have a := coord_sq_le z i; rw [abs_le]; constructor <;> nlinarith [sq_nonneg (z i + 1), sq_nonneg (z i - 1)]
    calc _ ≤ (1 + sq z) * Ga 1 z := by gcongr
      _ ≤ _ := by linarith [sq_Ga z]
  refine ⟨i2 i j, ?_⟩
  -- integrate `∂_i (z_j Ga)`
  let k : V → ℝ := fun z => z j * Ga 1 z
  have hk : ContDiff ℝ ∞ k := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).contDiff.mul (Ga_smooth 1)
  have e : ∀ z, pd i k z = (if i = j then 1 else 0) * Ga 1 z - 2 * (z i * z j * Ga 1 z) := by
    intro z
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt (x := z)
    have h2 := ((Ga_smooth 1).differentiable (by simp) z).hasFDerivAt
    have h3 := pd_Ga 1 i z
    unfold pd at h3 ⊢
    have h4 := h1.mul h2
    rw [show k = (fun z : V => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j) z) * Ga 1 from rfl, h4.fderiv]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, h3, ContinuousLinearMap.proj_apply]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Ne.symm hij]; ring
  have j1 : Integrable (pd i k) := by
    refine ((i0.const_mul (if i = j then 1 else 0)).sub ((i2 i j).const_mul 2)).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply, e]
  have h0 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure V))
    (f := fun _ => (1:ℝ)) (g := k) (v := Pi.single i 1)
    (by simp) (by simp only [one_mul]; exact j1) (by simpa using i1 j)
    (fun _ _ => differentiableAt_const _) (fun x _ => hk.differentiable (by simp) x)
  simp only [one_mul, fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, zero_mul,
    integral_zero, neg_zero] at h0
  have h0' : ∫ z, pd i k z = 0 := h0
  simp only [e] at h0'
  rw [integral_sub (i0.const_mul _) ((i2 i j).const_mul 2), integral_const_mul, integral_const_mul] at h0'
  change (if i = j then 1 else 0) * GI - _ = _ at h0'
  split_ifs at h0' ⊢ <;> linarith

theorem gmoment (a b : ℝ) (q : V) : ∫ z : V, (a + b*(q ⬝ᵥ z)^2) * Ga 1 z = GI * (a + b/2*sq q) := by
  have i0 := (Ga_int (t := 1) one_ne_zero).1
  have e : ∀ z : V, (a + b*(q ⬝ᵥ z)^2) * Ga 1 z = a * Ga 1 z + ∑ i, ∑ j, (b*q i*q j) * (z i * z j * Ga 1 z) := by
    intro z; simp only [dotProduct, Fin.sum_univ_three]; ring
  simp only [e]
  have hi : ∀ i j, Integrable fun z : V => (b*q i*q j) * (z i * z j * Ga 1 z) := fun i j => (moment2 i j).1.const_mul _
  rw [integral_add (i0.const_mul a) (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j),
    integral_const_mul, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  simp only [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul, (moment2 _ _).2]
  change a * GI + _ = _
  simp [sq, Fin.sum_univ_three]; ring

/-! ### Slices -/
theorem ball_slice {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ v in {v : V | R v < 1}, g (v 2) = ∫ s in Icc (-1:ℝ) 1, Real.pi*(1-s^2)*g s := by
  let T : Set (ℝ × (Fin 2 → ℝ)) := {q | q.2 0^2 + q.2 1^2 < 1 - q.1^2}
  have hT : MeasurableSet T := by apply measurableSet_lt <;> fun_prop
  have hp := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2
  have hs : {z : V | R z < 1} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2) ⁻¹' T := by
    ext z
    have hr : R z < 1 ↔ (R z)^2 < 1 := by rw [sq_lt_one_iff₀ (R_nonneg z)]
    simp only [mem_ofPred_eq, mem_preimage, T, hr, R_sq]
    change _ ↔ z 0^2 + z 1^2 < 1 - z 2^2
    constructor <;> intro h <;> linarith
  have h1 := hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun q => g q.1) T
  rw [← hs] at h1
  refine Eq.trans (by rfl) (h1.trans ?_)
  rw [← integral_indicator hT, Measure.volume_eq_prod]
  have hsub : ∀ q : ℝ × (Fin 2 → ℝ), q ∈ T → q.1 ∈ Icc (-1:ℝ) 1 := by
    intro q hq
    have hq' : q.2 0^2 + q.2 1^2 < 1 - q.1^2 := hq
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]))
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hTfin : (volume.prod volume) T ≠ ⊤ := by
    have h2 := hp.measure_preimage hT.nullMeasurableSet
    rw [← hs, ball] at h2
    change volume T ≠ ⊤
    rw [← h2]; exact ENNReal.ofReal_ne_top
  have hi : Integrable (T.indicator fun q : ℝ × (Fin 2 → ℝ) => g q.1) (volume.prod volume) := by
    rw [integrable_indicator_iff hT]
    refine Integrable.mono' (integrableOn_const hTfin (C := C)) (by fun_prop : Continuous fun q : ℝ × (Fin 2 → ℝ) => g q.1).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hT] with q hq using hC _ (hsub q hq)
  rw [integral_prod _ hi]
  have e : ∀ s : ℝ, ∫ w, T.indicator (fun q : ℝ × (Fin 2 → ℝ) => g q.1) (s, w) =
      (Icc (-1:ℝ) 1).indicator (fun s => Real.pi*(1-s^2)*g s) s := by
    intro s
    have hm : MeasurableSet {w : Fin 2 → ℝ | w 0^2 + w 1^2 < 1 - s^2} := by apply measurableSet_lt <;> fun_prop
    have e1 : (fun w => T.indicator (fun q : ℝ × (Fin 2 → ℝ) => g q.1) (s, w)) =
        {w : Fin 2 → ℝ | w 0^2 + w 1^2 < 1 - s^2}.indicator fun _ => g s := by
      ext w; rfl
    rw [e1, integral_indicator hm, setIntegral_const, measureReal_def, disc_open, smul_eq_mul]
    by_cases h : s ∈ Icc (-1:ℝ) 1
    · rw [indicator_of_mem h, ENNReal.toReal_ofReal]
      have : s^2 ≤ 1 := by have := h.1; have := h.2; nlinarith
      have := Real.pi_pos; apply mul_nonneg this.le; linarith
    · rw [indicator_of_notMem h, ENNReal.ofReal_of_nonpos]
      · simp
      have : 1 < s^2 := by
        by_contra hh
        exact h (abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)))
      have := Real.pi_pos; nlinarith
  simp only [e]
  rw [integral_indicator measurableSet_Icc]

/-- slices of the ball in a general direction -/
theorem ball_dir {g : ℝ → ℝ} (hg : Continuous g) (η : V) :
    ∫ v in {v : V | R v < 1}, g (η ⬝ᵥ v) = ∫ s in Icc (-1:ℝ) 1, Real.pi*(1-s^2)*g (R η * s) := by
  have hm : MeasurableSet {v : V | R v < 1} := measurableSet_lt R_meas measurable_const
  by_cases h0 : η = 0
  · subst h0
    have h := ball_slice (g := fun _ => g 0) continuous_const
    simpa [Pole.R] using h
  have hr := Pole.rpos h0
  obtain ⟨O, hO, hOe⟩ := exists_orth (u := (R η)⁻¹ • η) (by
    have : sq ((R η)⁻¹ • η) = (R η)⁻¹^2 * sq η := by
      simp only [sq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [this, sq_eq]; field_simp)
  have hd : O.det ≠ 0 := by
    intro h; have := orth_det hO; rw [h] at this; simp at this
  have h9 := ball_slice (g := fun s => g (R η * s)) (by fun_prop)
  rw [← h9, ← integral_indicator hm, ← integral_indicator hm]
  have h1 := mat_int hd ({v : V | R v < 1}.indicator fun v => g (η ⬝ᵥ v))
  rw [orth_det hO, inv_one, one_mul] at h1
  rw [← h1]
  congr 1; ext v
  have hRO : R (O *ᵥ v) = R v := by
    have := orth_sq hO v
    rw [sq_eq, sq_eq] at this
    exact (pow_left_inj₀ (R_nonneg _) (R_nonneg _) two_ne_zero).mp this
  have hdot : η ⬝ᵥ (O *ᵥ v) = R η * v 2 := by
    have : η = R η • (O *ᵥ ez) := by rw [hOe, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    conv_lhs => rw [this]
    rw [smul_dotProduct, smul_eq_mul]; congr 1
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hO, one_mulVec]
    simp [ez]
  by_cases hv : R v < 1
  · rw [indicator_of_mem (show O *ᵥ v ∈ {v : V | R v < 1} from by change R _ < 1; rwa [hRO]),
      indicator_of_mem (show v ∈ {v : V | R v < 1} from hv), hdot]
  · rw [indicator_of_notMem (show O *ᵥ v ∉ {v : V | R v < 1} from by change ¬ R _ < 1; rwa [hRO]),
      indicator_of_notMem (show v ∉ {v : V | R v < 1} from hv)]

end OpenRange
