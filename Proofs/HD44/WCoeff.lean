import HD44.RDensityDesign
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Wild45 (W₁ W₂)
open TrialPoly (uniformPrice uniformPrice_one fitted_blocks paid_center
  output_center_budget horizontal_coef coeff_mass coefficients)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L K H B A κ T J q t η a D δ b ρ : ℝ}
variable {F : Mat p} {ν : ProbabilityMeasure ℝ} {ω : Weights p C}


/-- This bound for the trial polynomial uses only center derivatives,
independently of any frequency or spatial approximation. -/
theorem trial_coeff (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (ok : good P M 1 δ ω Y) (pa : padded η t)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ A) (ap : 1 ≤ A) (we : ω.w = invoice F q A) :
    ∀ j, ∑ i,|coefficients n (TrialPoly.chart Y q t) j i| ≤ trialR η M K T κ := by
  obtain ⟨sb,cb⟩ := fitted_blocks mn ep kp ku law loc lo rs pa ok.1
  have bn := zero_le_one.trans (uniformPrice_one η κ loc.Ap)
  have raw := paid_center mn ep kp ku law fac loc lo rs pa ok bn ba ap we sb cb
  have h := output_center_budget mn ep kp ku law loc lo rs pa ok
    (add_nonneg (exp_pos _).le zero_le_one) raw.center
  exact coeff_mass (horizontal_coef (Tilt.fitted_central mn ep kp ku law loc lo rs ok.1 pa)
    (fun j k hk hu => (h j k hk hu).trans (le_max_right _ _)))

theorem eventually_level (L : ℝ) : ∀ᶠ δ in 𝓝[>] (0:ℝ), L*√δ ≤ 1 := by
  have h : ContinuousAt (fun t : ℝ => L*√t) 0 := by fun_prop
  exact (h.eventually (gt_mem_nhds (b:=(1:ℝ)) (by norm_num))).mono
    (fun _ x => le_of_lt x) |>.filter_mono nhdsWithin_le_nhds

theorem level_of_strip (dp : 0 < δ) (strip : L^2/2*δ ≤ 1/2) : L*√δ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt dp.le]
  linarith only [strip]

theorem both_levels {V c d z : ℝ} (cst : Constants η J 1 L δ)
    (vp : 0 < V) (sm : V < δ) (ld : L*√δ ≤ 1)
    (cs : |c| ≤ (2*C+1)*√V)
    (eq : d = HD44.Six.scale J 1*V) (zn : 0 ≤ z) (zu : z ≤ L*V) (a : ℝ) :
    |(a-c-L*V+d+z)-a| ≤ (2*C+2)*√V ∧ |(a-c+L*V-d-z)-a| ≤ (2*C+2)*√V := by
  have sn : 0 ≤ HD44.Six.scale J 1 := by
    have := cst.jp
    unfold HD44.Six.scale
    positivity
  have sl : HD44.Six.scale J 1 ≤ L := by linarith only [cst.large,sq_nonneg J,sn]
  have dn : 0 ≤ d := eq.symm ▸ mul_nonneg sn vp.le
  have du : d ≤ L*V := eq.symm ▸ mul_le_mul_of_nonneg_right sl vp.le
  have lu : L*V ≤ √V := by
    have le := (mul_le_mul_of_nonneg_left (sqrt_le_sqrt sm.le) cst.lp.le).trans ld
    have he := mul_le_mul_of_nonneg_right le (sqrt_nonneg V)
    rwa [mul_assoc,←sq,Real.sq_sqrt vp.le,one_mul] at he
  obtain ⟨cl,cu⟩ := abs_le.mp cs
  constructor <;> exact abs_le.mpr ⟨by linarith only [cl,cu,dn,du,zn,zu,lu],
    by linarith only [cl,cu,dn,du,zn,zu,lu]⟩


theorem trial_correction
    (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (ep : 0 < η) (ac : a ∈ Set.Icc η (1-η))
    (ap : 1 ≤ A) (pr : Tilt.Jet.Score.price η T κ ≤ D) (dn : 1 ≤ D) (fb : 1 ≤ D*fittedBase M T κ)
    (costs : FaceBudget η T K M (6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ))) A B H)
    (we : ω.w = invoice F q A)
    (ok : good P M 1 δ ω Y) (hv : ν = W₁ ∨ ν = W₂) :
    |coeffAt ν (jetH q a) (jetG q a) Y| ≤ (2*C+1)*√(HD44.budget n 0 ω Y) := by
  have cost : ∀ j, expenses F q A j ≤ ω.w j := by
    intro j
    rw [we, invoice]
    linarith [(uniformWeights p).nn j]
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2,ep]
  obtain ⟨d₄,d₂₂,d₆⟩ := fitted_relative_all mn ep kp ku law loc lo rs ok.1 pa pr
  have words : Tilt.Jet.WordFit Y q a F (D*fittedBase M T κ) :=
    ⟨Tilt.Jet.fit_relative_words mn ep kp ku law fac loc lo rs ok.1 pa dn d₄,
     Tilt.Jet.fit_relative_words mn ep kp ku law fac loc lo rs ok.1 pa dn d₂₂,
     Tilt.Jet.fit_relative_words mn ep kp ku law fac loc lo rs ok.1 pa dn d₆⟩
  have hw := Tilt.Jet.invoice_incidence costs.dn ap costs.da we
  have bound := fun r hx => Tilt.Jet.fit_faces_bound mn ep kp ku law fac loc lo rs ok.1 pa
    costs.dn hw (Tilt.Jet.word_fit (zero_le_one.trans fb) words) costs.h1 (costs.h4 r hx) costs.h6 costs.fit
  have hsize := bound (Wild45.raw ν 4) (Or.inr (hv.imp
    (fun h => congrArg (fun μ => Wild45.raw μ 4) h) (fun h => congrArg (fun μ => Wild45.raw μ 4) h)))
  let V := HD44.budget n 0 ω Y
  have cs : |coeffAt ν (jetH q a) (jetG q a) Y| ≤ (2*C+1)*√V := by
    rw [←fitJet_law]
    exact local_size_fitted ap cost (fitJet_empty _ _ _ _) (hsize.size ap)
  exact cs

theorem invoice_mono {A₀ : ℝ} (ap : 1 ≤ A₀) (aa : A₀ ≤ A) (F : Mat p) (q : ℝ) (j : Fin p) :
    invoice F q A₀ j ≤ invoice F q A j := by
  unfold invoice
  refine add_le_add (add_le_add le_rfl ?_) le_rfl
  unfold expenses OrdinaryWildThreeHalves.AdaptiveSieve.coeff
  apply sum_le_sum
  intro I _
  split
  · have an := zero_le_one.trans ap
    have h : cover (table F q) A₀ I ≤ cover (table F q) A I :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ an aa _) (joint_nn (table_nn _ _) _)
    exact mul_le_mul (pow_le_pow_left₀ an aa (I.card+1)) h
      (cover_nn (table_nn _ _) an _) (fc_nn (ap.trans aa) _)
  · exact le_rfl

theorem budget_mono {C₀ : ℝ} {ω₀ : Weights p C₀}
    (le : ∀ j, ω₀.w j ≤ ω.w j) (Y : Rows n p) :
    HD44.budget n 0 ω₀ Y ≤ HD44.budget n 0 ω Y := by
  unfold HD44.budget HD44.bill
  exact add_le_add le_rfl (sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
    (le j) (col_nn le_rfl (by unfold widthScale; positivity) _ _))

/-- Freeze a smaller invoice before choosing the approximation constants.
Only the correction uses that invoice. Both displacements retain the actual
budget of the larger invoice. -/
theorem uniform_trial_levels (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (b ρ : ℝ) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ᶠ A in atTop, ∀ᶠ J in atTop, ∀ᶠ L in atTop,
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ (n p : ℕ) [NeZero n] [NeZero p],
    goalRate n p < window η M K T κ → ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T → lowerChart P n M 4 q η →
    ∀ F : Mat p, Factor P F → ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
    ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ ν, ν = W₁ ∨ ν = W₂ →
    let V := HD44.budget n 0 ω Y
    let c := coeffAt ν (jetH q a) (jetG q a) Y
    let d := HD44.Six.scale J 1*V
    let z := fee M K T κ * goalRate n p
    |(a-c-L*V+d+z)-a| ≤ U*√V ∧ |(a-c+L*V-d-z)-a| ≤ U*√V := by
  let D := Tilt.Jet.Score.price η T κ
  have dn : 1 ≤ D := Tilt.Jet.Score.price_one kp η T
  have fb := one_le_mul_of_one_le_of_one_le dn (fittedBase_one kp (zero_le_one.trans tu) M)
  have an : 0 ≤ 6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ)) := by
    have hh := zero_le_one.trans fb
    unfold Tilt.Jet.wordFactor
    positivity
  obtain ⟨H,bu⟩ := eventually_face_budget η T K M an
  obtain ⟨A₀,ap,be⟩ := ((eventually_ge_atTop (2:ℝ)).and bu).exists
  obtain ⟨B,costs⟩ := be.exists
  let C := |reserveMass A₀ K T|
  have cn : 0 ≤ C := abs_nonneg _
  have a1 : 1 ≤ A₀ := by linarith only [ap]
  refine ⟨2*C+2,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop A₀] with A aa
  filter_upwards [Correction.tuning ep (le_refl (1:ℝ)) M K 1 1] with J hJ
  filter_upwards [hJ,eventually_ge_atTop (fee M K T κ)] with L hL fl
  filter_upwards [hL] with δ hδ
  intro n p hn hp rs P law a ac q loc lo F fac ω we Y ok ν hv
  obtain ⟨ω₀,we₀,_,_⟩ := invoice_exists ku law fac loc ap
  have wl (j : Fin p) : ω₀.w j ≤ ω.w j := by
    rw [we₀,we]
    exact invoice_mono a1 aa F q j
  have vl := budget_mono wl Y
  have ok₀ : good P M 1 δ ω₀ Y := ⟨ok.1,ok.2.1,vl.trans_lt ok.2.2⟩
  let V := HD44.budget n 0 ω Y
  have cs : |coeffAt ν (jetH q a) (jetG q a) Y| ≤ (2*C+1)*√V := by
    have h := trial_correction mn kp ku law fac loc lo rs ep ac a1 le_rfl dn fb costs we₀ ok₀ hv
    exact h.trans (mul_le_mul
      (add_le_add (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 2)) le_rfl)
      (sqrt_le_sqrt vl) (sqrt_nonneg _) (by positivity))
  have vp : 0 < V := budget_pos le_rfl _ _
  have fp := fee_nn (M:=M) (K:=K) (T:=T) kp
  have zu : fee M K T κ*goalRate n p ≤ L*V :=
    (mul_le_mul_of_nonneg_left (rate_le Y ω) fp).trans (mul_le_mul_of_nonneg_right fl vp.le)
  exact both_levels hδ.constants vp ok.2.2 (level_of_strip hδ.constants.dp hδ.strip)
    cs rfl (mul_nonneg fp goal_pos.le) zu a

end HD44.Six.Counts.SparseRank.Tiles
