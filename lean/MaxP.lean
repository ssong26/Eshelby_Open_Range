import Sign

/-! Lemma 4.1, conclusion: `∂₃w ≤ 0` outside `closure Ω`. -/

open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff
noncomputable section
namespace OpenRange

/-- mean value property of `∂₃w`, local version -/
theorem Sys.d3_mean_loc {U : Set V} {f : V → ℝ} (H : Sys U f) {O : Set V} (hO : IsOpen O)
    (hOU : ∀ z ∈ O, z ∉ U) {x : V} (hx : x ∈ O) :
    ∃ t : ℝ, 0 < t ∧ (∀ y, ‖y‖ ≤ BB → x + t • y ∈ O) ∧
      ∫ y, d3 f (x + t • y) * eta 1 y = Z 1 * d3 f x := by
  obtain ⟨s, hs, hsO⟩ := Metric.isOpen_iff.mp hO x hx
  have hBB := BB_pos
  have het := eta_test one_pos'
  let t := s/(4*BB)
  have ht : 0 < t := by positivity
  have hBt : BB*t = s/4 := by simp only [t]; field_simp
  have hn : ∀ y : V, ‖y‖ ≤ BB → ‖t • y‖ ≤ s/4 := by
    intro y hy
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht, ← hBt, mul_comm]; gcongr
  have hmem : ∀ y, ‖y‖ ≤ BB → x + t • y ∈ O := by
    intro y hy
    apply hsO
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    linarith [hn y hy]
  have hd : ∀ x', ‖x' - x‖ ≤ s/4 → d3 f x' = DW f x' t := by
    intro x' hx'
    refine (H.d3_eq (s := s/2) (fun z hz => hOU z (hsO ?_)) ht (by linarith)).deriv
    rw [mem_ball_iff_norm]
    calc ‖z - x‖ = ‖(z - x') + (x' - x)‖ := by congr 1; abel
      _ ≤ _ := norm_add_le _ _
      _ < s := by linarith
  refine ⟨t, ht, hmem, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ, ∀ x', DW f x' t = k * ∫ z, f (x' + t • z) * e3 z :=
    ⟨_, fun x' => DW_eq f x' ht⟩
  have e1 : ∀ y, d3 f (x + t • y) * eta 1 y =
      k * ∫ z, f (x + t • y + t • z) * e3 z * eta 1 y := by
    intro y
    by_cases hy : ‖y‖ ≤ BB
    · rw [hd _ (by rw [add_sub_cancel_left]; exact hn y hy), hk, integral_mul_const]; ring
    · rw [BB_eta (not_le.mp hy).le]; simp
  simp only [e1]
  rw [integral_const_mul]
  have hc := H.cont
  have he := het.smooth.continuous
  have he3 := e3_test.smooth.continuous
  have hsw : ∫ y, ∫ z, f (x + t • y + t • z) * e3 z * eta 1 y =
      ∫ z, ∫ y, f (x + t • y + t • z) * e3 z * eta 1 y := by
    apply integral_integral_swap_of_hasCompactSupport
    · unfold Function.uncurry; fun_prop
    · refine HasCompactSupport.intro
        ((isCompact_closedBall (0:V) BB).prod (isCompact_closedBall (0:V) BB)) ?_
      rintro ⟨y, z⟩ h
      simp only [Set.mem_prod, mem_closedBall_zero_iff, not_and_or, not_le] at h
      rcases h with h | h
      · simp [Function.uncurry, BB_eta h.le]
      · simp [Function.uncurry, BB_e3 h.le]
  rw [hsw]
  have e2 : ∀ z, ∫ y, f (x + t • y + t • z) * e3 z * eta 1 y = Z 1 * (f (x + t • z) * e3 z) := by
    intro z
    by_cases hz : ‖z‖ ≤ BB
    · have m := H.mean (x := x + t • z) (s := s/2) (t := t) (by
        intro z' hz'
        apply hOU z' (hsO _)
        rw [mem_ball_iff_norm]
        calc ‖z' - x‖ = ‖(z' - (x + t • z)) + t • z‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
          _ < s := by linarith [hn z hz]) ht (by linarith)
      rw [W_eq 1 f _ ht] at m
      calc _ = ∫ y, e3 z * (f (x + t • z + t • y) * eta 1 y) := by
            congr 1; ext y; rw [show x + t • y + t • z = x + t • z + t • y by abel]; ring
        _ = _ := by rw [integral_const_mul, m]; ring
    · simp [BB_e3 (not_le.mp hz).le]
  simp only [e2]
  rw [integral_const_mul, hd x (by simp; positivity), hk]
  ring

/-- strong maximum principle, local form -/
theorem Sys.max_open {U : Set V} {f : V → ℝ} (H : Sys U f) {O : Set V} (hO : IsOpen O)
    (hOU : ∀ z ∈ O, z ∉ U) {M : ℝ} (hle : ∀ x ∈ O, d3 f x ≤ M) :
    IsOpen {x | x ∈ O ∧ d3 f x = M} := by
  have hBB := BB_pos
  have het := eta_test one_pos'
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, hxM⟩
  obtain ⟨t, ht, hmem, hm⟩ := H.d3_mean_loc hO hOU hx
  have hnn : ∀ y, 0 ≤ (M - d3 f (x + t • y)) * eta 1 y := by
    intro y
    by_cases hy : ‖y‖ ≤ BB
    · exact mul_nonneg (sub_nonneg.mpr (hle _ (hmem y hy))) (eta_nonneg 1 y)
    · rw [BB_eta (not_le.mp hy).le, mul_zero]
  have hc : Continuous fun y => (M - d3 f (x + t • y)) * eta 1 y := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases hy : ‖y‖ ≤ BB
    · have h1 := H.d3_cont hO hOU (hmem y hy)
      have h2 : ContinuousAt (fun y : V => d3 f (x + t • y)) y :=
        ContinuousAt.comp (f := fun y : V => x + t • y) h1 (by fun_prop)
      exact (continuousAt_const.sub h2).mul het.smooth.continuous.continuousAt
    · have : (fun y => (M - d3 f (x + t • y)) * eta 1 y) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.mp hy)]
          with y' hy'
        rw [BB_eta (le_of_lt hy'), mul_zero]
      exact continuousAt_const.congr this.symm
  have hi2 : Integrable fun y => (M - d3 f (x + t • y)) * eta 1 y :=
    hc.integrable_of_hasCompactSupport het.cpt.mul_left
  have hi : Integrable fun y => d3 f (x + t • y) * eta 1 y := by
    refine ((het.integrable.const_mul M).sub hi2).congr (Eventually.of_forall fun y => ?_)
    simp only [Pi.sub_apply]; ring
  have hz : ∫ y, (M - d3 f (x + t • y)) * eta 1 y = 0 := by
    have : ∀ y, (M - d3 f (x + t • y)) * eta 1 y = M * eta 1 y - d3 f (x + t • y) * eta 1 y :=
      fun y => by ring
    simp only [this]
    rw [integral_sub (het.integrable.const_mul M) hi, hm, integral_const_mul, hxM]
    unfold Z; ring
  have h0 := (integral_eq_zero_iff_of_nonneg hnn hi2).mp hz
  have h0' : (fun y => (M - d3 f (x + t • y)) * eta 1 y) = 0 :=
    Continuous.ae_eq_iff_eq volume hc continuous_zero |>.mp h0
  have hη0 : ∀ᶠ y : V in 𝓝 0, 0 < eta 1 y := by
    apply het.smooth.continuous.continuousAt.eventually_const_lt
    exact (eta_nonneg 1 0).lt_of_ne' eta_zero_ne
  have hyB : ∀ᶠ y : V in 𝓝 0, ‖y‖ ≤ BB := by
    filter_upwards [Metric.ball_mem_nhds (0:V) hBB] with y hy
    exact (mem_ball_zero_iff.mp hy).le
  have hgood : ∀ᶠ y : V in 𝓝 0, x + t • y ∈ {x | x ∈ O ∧ d3 f x = M} := by
    filter_upwards [hη0, hyB] with y h1 h2
    refine ⟨hmem y h2, ?_⟩
    have := congrFun h0' y
    have h3 := (mul_eq_zero.mp this).resolve_right h1.ne'
    linarith
  have hmap : Tendsto (fun z : V => t⁻¹ • (z - x)) (𝓝 x) (𝓝 0) := by
    have : Continuous fun z : V => t⁻¹ • (z - x) := by fun_prop
    simpa using this.tendsto x
  filter_upwards [hmap.eventually hgood] with z hz
  rwa [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel] at hz

/-- a positive supremum is not attained outside `closure Ω` -/
theorem Sys.not_attained {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) {M R β : ℝ} (hβ : 0 ≤ β) (hMβ : β < M)
    (hle : ∀ x ∉ closure Ω, d3 w x ≤ M) (hfar : ∀ x, R ≤ ‖x‖ → d3 w x ≤ β) {p : V}
    (hp : p ∉ closure Ω) (hpM : d3 w p = M) : False := by
  have hM : 0 < M := hβ.trans_lt hMβ
  have hO : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  have hOU : ∀ z ∈ (closure Ω)ᶜ, z ∉ Ω := fun z hz h => hz (subset_closure h)
  let C := {x | x ∈ (closure Ω)ᶜ ∧ d3 w x = M}
  have hCo : IsOpen C := H.max_open hO hOU hle
  have hpC : p ∈ C := ⟨hp, hpM⟩
  have hCb : C ⊆ Metric.closedBall 0 R := by
    rintro x ⟨-, hx⟩
    rw [mem_closedBall_zero_iff]
    by_contra h
    have := hfar x (not_le.mp h).le
    linarith
  have hK : IsCompact (closure C) :=
    (isCompact_closedBall (0:V) R).of_isClosed_subset isClosed_closure
      (closure_minimal hCb Metric.isClosed_closedBall)
  have hedge : ∀ z ∈ closure C, z ∉ C → w z = 0 := by
    intro z hz hzC
    by_contra h0
    have hzO : z ∈ (closure Ω)ᶜ := fun h => h0 (H.zero_closure h)
    apply hzC
    refine ⟨hzO, ?_⟩
    have hc := H.d3_cont hO hOU hzO
    by_contra hne
    have h1 : ∀ᶠ y in 𝓝 z, d3 w y ≠ M := hc.eventually_ne hne
    obtain ⟨y, hy, hyC⟩ := mem_closure_iff_nhds.mp hz _ h1
    exact hy hyC.2
  have hder : ∀ z ∈ C, HasDerivAt (fun τ : ℝ => w (z + τ • ez)) M 0 := by
    rintro z ⟨hz, hzM⟩
    obtain ⟨s, hs, h⟩ := H.d3_has hO hOU hz
    rw [← hzM]; exact (h s hs le_rfl).2.1
  have hline : ∀ z ∈ C, ∀ᶠ τ : ℝ in 𝓝 0, z + τ • ez ∈ C := by
    intro z hz
    have : Continuous fun τ : ℝ => z + τ • ez := by fun_prop
    apply this.continuousAt.eventually_mem
    simpa using hCo.mem_nhds hz
  have hne : (closure C).Nonempty := ⟨p, subset_closure hpC⟩
  obtain ⟨a, ha, hmax⟩ := hK.exists_isMaxOn hne H.cont.continuousOn
  obtain ⟨b, hb, hmin⟩ := hK.exists_isMinOn hne H.cont.continuousOn
  have ha0 : a ∉ C := by
    intro haC
    have : IsLocalMax (fun τ : ℝ => w (a + τ • ez)) 0 := by
      filter_upwards [hline a haC] with τ hτ
      simpa using hmax (subset_closure hτ)
    exact hM.ne' (this.hasDerivAt_eq_zero (hder a haC))
  have hb0 : b ∉ C := by
    intro hbC
    have : IsLocalMin (fun τ : ℝ => w (b + τ • ez)) 0 := by
      filter_upwards [hline b hbC] with τ hτ
      simpa using hmin (subset_closure hτ)
    exact hM.ne' (this.hasDerivAt_eq_zero (hder b hbC))
  have hz0 : ∀ z ∈ C, w z = 0 := by
    intro z hz
    have h1 : w z ≤ w a := hmax (subset_closure hz)
    have h2 : w b ≤ w z := hmin (subset_closure hz)
    rw [hedge a ha ha0] at h1
    rw [hedge b hb hb0] at h2
    linarith
  have h3 : HasDerivAt (fun τ : ℝ => w (p + τ • ez)) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [hline p hpC] with τ hτ using hz0 _ hτ
  exact hM.ne' ((hder p hpC).unique h3)

theorem hfr {Ω S : Set V} (ho : IsOpen Ω) (hS : IsPreconnected S) (h1 : ∃ z ∈ S, z ∈ Ω)
    (h2 : ∃ z ∈ S, z ∉ Ω) : ∃ u ∈ S, u ∈ frontier Ω := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, haΩ⟩ := h1
  obtain ⟨b, hb, hbΩ⟩ := h2
  rw [ho.frontier_eq] at hcon
  have hc : ∀ z ∈ S, z ∉ Ω → z ∈ (closure Ω)ᶜ := fun z hz hzΩ h => hcon z hz ⟨h, hzΩ⟩
  obtain ⟨z, -, h3, h4⟩ := hS Ω (closure Ω)ᶜ ho isClosed_closure.isOpen_compl
    (fun z hz => (em (z ∈ Ω)).elim Or.inl fun h => Or.inr (hc z hz h))
    ⟨a, ha, haΩ⟩ ⟨b, hb, hc b hb hbΩ⟩
  exact h4 (subset_closure h3)

theorem Sys.d3_bdd {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (hb : Bornology.IsBounded Ω)
    (hI : InnerBall Ω) (hne : closure Ω ≠ ∅) {R β : ℝ} (hfar : ∀ x, R ≤ ‖x‖ → d3 w x ≤ β) :
    ∃ B, ∀ x ∉ closure Ω, d3 w x ≤ B := by
  obtain ⟨L, r₂, hL, hr₂, hlip⟩ := H.lip hb hI hne
  have hO : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  have hOU : ∀ z ∈ (closure Ω)ᶜ, z ∉ Ω := fun z hz h => hz (subset_closure h)
  let K := Metric.closedBall (0:V) R ∩ {x | r₂/2 ≤ Metric.infDist x (closure Ω)}
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right
    (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
  have hKO : K ⊆ (closure Ω)ᶜ := by
    rintro x ⟨-, hx⟩ h
    have hx' : r₂/2 ≤ Metric.infDist x (closure Ω) := hx
    rw [Metric.infDist_zero_of_mem h] at hx'
    linarith
  obtain ⟨B, hB⟩ := hK.bddAbove_image (f := d3 w)
    (fun x hx => (H.d3_cont hO hOU (hKO hx)).continuousWithinAt)
  refine ⟨max (max B L) β, fun x hx => ?_⟩
  by_cases h1 : R ≤ ‖x‖
  · exact (hfar x h1).trans (le_max_right _ _)
  by_cases h2 : r₂/2 ≤ Metric.infDist x (closure Ω)
  · exact (hB ⟨x, ⟨by simpa using (not_le.mp h1).le, h2⟩, rfl⟩).trans
      ((le_max_left _ _).trans (le_max_left _ _))
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨s, hs, h⟩ := H.d3_has hO hOU hx
  have hd := (h s hs le_rfl).2.1
  refine le_of_abs_le (hd.le_of_lip' hL ?_)
  have hc : Continuous fun τ : ℝ => Metric.infDist (x + τ • ez) (closure Ω) :=
    (Metric.continuous_infDist_pt _).comp (by fun_prop)
  have h3 : ∀ᶠ τ : ℝ in 𝓝 0, Metric.infDist (x + τ • ez) (closure Ω) < r₂ := by
    apply hc.continuousAt.eventually_lt continuousAt_const
    simp only [zero_smul, add_zero]
    linarith [not_le.mp h2]
  filter_upwards [h3] with τ hτ
  have := hlip (x + τ • ez) x hτ.le (by linarith [not_le.mp h2])
  rw [add_sub_cancel_left, norm_smul, ez_norm, mul_one] at this
  simpa [Real.norm_eq_abs] using this

/-- **Lemma 4.1**, general form: a bound `β ≥ 0` for `∂₃w` far away holds everywhere outside
    the closure of a bounded Lipschitz domain. -/
theorem Sys.d3_le_far {Ω : Set V} {w : V → ℝ} (H : Sys Ω w) (ho : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (hΩ : LipDom Ω) (hn : Ω.Nonempty) {R β : ℝ} (hβ : 0 ≤ β)
    (hfar : ∀ x, R ≤ ‖x‖ → d3 w x ≤ β) : ∀ x ∉ closure Ω, d3 w x ≤ β := by
  have hne : closure Ω ≠ ∅ := nonempty_iff_ne_empty.mp hn.closure
  obtain ⟨B, hB⟩ := H.d3_bdd hb (hΩ.inner ho hb) hne hfar
  by_contra hcon
  push Not at hcon
  obtain ⟨x₀, hx₀, hpos⟩ := hcon
  let S := d3 w '' (closure Ω)ᶜ
  have hSb : BddAbove S := ⟨B, by rintro _ ⟨x, hx, rfl⟩; exact hB x hx⟩
  have hSn : S.Nonempty := ⟨_, x₀, hx₀, rfl⟩
  let M := sSup S
  have hle : ∀ x ∉ closure Ω, d3 w x ≤ M := fun x hx => le_csSup hSb ⟨x, hx, rfl⟩
  have hMβ : β < M := hpos.trans_le (hle x₀ hx₀)
  have hM : 0 < M := hβ.trans_lt hMβ
  obtain ⟨q, -, hq, hqS⟩ := exists_seq_tendsto_sSup hSn hSb
  have hev : ∀ᶠ n in atTop, β < q n := hq.eventually_const_lt hMβ
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  choose X hXO hXq using fun n => hqS (n + N)
  have hXpos : ∀ n, β < d3 w (X n) := fun n => by rw [hXq]; exact hN _ (by omega)
  have hXlim : Tendsto (fun n => d3 w (X n)) atTop (𝓝 M) := by
    simp only [hXq]; exact (tendsto_add_atTop_iff_nat N).mpr hq
  have hXb : ∀ n, X n ∈ Metric.closedBall (0:V) R := by
    intro n
    rw [mem_closedBall_zero_iff]
    by_contra h
    exact absurd (hfar _ (not_le.mp h).le) (not_le.mpr (hXpos n))
  let F : Ultrafilter ℕ := hyperfilter ℕ
  have hF : (F : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨p, -, hp⟩ := (isCompact_closedBall (0:V) R).ultrafilter_le_nhds (F.map X) (by
    rw [Filter.le_principal_iff]
    exact Filter.mem_map.mpr (Eventually.of_forall hXb))
  have hXp : Tendsto X F (𝓝 p) := hp
  have hXM : Tendsto (fun n => d3 w (X n)) F (𝓝 M) := hXlim.mono_left hF
  have hO : IsOpen (closure Ω)ᶜ := isClosed_closure.isOpen_compl
  have hOU : ∀ z ∈ (closure Ω)ᶜ, z ∉ Ω := fun z hz h => hz (subset_closure h)
  by_cases hpc : p ∈ closure Ω
  · have hpf : p ∈ frontier Ω := by
      rw [ho.frontier_eq]
      refine ⟨hpc, fun h => ?_⟩
      obtain ⟨n, hn⟩ := (hXp.eventually (ho.mem_nhds h)).exists
      exact hXO n (subset_closure hn)
    have hK : IsCompact (frontier Ω) :=
      hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
    choose Y hYf hYd using fun n => hK.exists_infDist_eq_dist ⟨p, hpf⟩ (X n)
    have hYle : ∀ n, ‖X n - Y n‖ ≤ ‖X n - p‖ := by
      intro n
      rw [← dist_eq_norm, ← hYd, ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hpf
    have hXp0 : Tendsto (fun n => ‖X n - p‖) F (𝓝 0) := by
      simpa using (hXp.sub_const p).norm
    have hr0 : Tendsto (fun n => ‖X n - Y n‖) F (𝓝 0) :=
      squeeze_zero (fun _ => norm_nonneg _) hYle hXp0
    have hYp : Tendsto Y F (𝓝 p) := by
      have := hXp.sub (tendsto_zero_iff_norm_tendsto_zero.mpr hr0)
      simpa using this
    refine no_boundary_sup H ho hb hΩ hM hle F X Y hpf hYf hYp (fun n => ?_) hr0 ?_ hXM
    · rw [norm_pos_iff, sub_ne_zero]
      intro h
      exact hXO n (h ▸ (hYf n).1)
    · intro n z hz hzΩ
      have hpre : IsPreconnected (Metric.ball (X n) ‖X n - Y n‖) :=
        (convex_ball _ _).isPreconnected
      have hrp : 0 < ‖X n - Y n‖ := (norm_nonneg _).trans_lt hz
      obtain ⟨u, hu, huf⟩ := hfr ho hpre
        ⟨z, mem_ball_iff_norm.mpr hz, hzΩ⟩
        ⟨X n, Metric.mem_ball_self hrp, fun h => hXO n (subset_closure h)⟩
      have h1 := Metric.infDist_le_dist_of_mem (x := X n) huf
      rw [hYd, dist_eq_norm] at h1
      rw [Metric.mem_ball, dist_comm] at hu
      linarith
  · refine H.not_attained hβ hMβ hle hfar hpc ?_
    exact tendsto_nhds_unique ((H.d3_cont hO hOU hpc).tendsto.comp hXp) hXM

end OpenRange
