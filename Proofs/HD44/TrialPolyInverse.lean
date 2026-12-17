import HD44.TrialPolyBranch
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

open scoped ContDiff
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [FiniteDimensional ℝ X] {u r : ℝ} {x : X} {F : X × ℝ → ℝ}

/-- The local graph must coincide with the first rational crossing,
even at nearby off-design parameters where global monotonicity is unknown. -/
theorem branch_smooth (qu : q < u) (eq : F (0,u) = t)
    (hf : ContDiffAt ℝ ∞ F (0,u)) (hp : 0 < fderiv ℝ F (0,u) (0,1))
    (mono : Monotone (fun s => F (0,s)))
    (hc : ∀ s ∈ Set.Icc q u,ContinuousAt F (0,s)) :
    ContDiffAt ℝ ∞ (fun y => firstCross F y q t) 0 := by
  obtain ⟨g,hg,sm,ri,_⟩ := Tilt.local_graph hf hp.ne'
  rw [eq] at hg sm ri
  obtain ⟨l,h,hu,me⟩ := mono_near hf hp
  obtain ⟨r,lr,ru⟩ := exists_between hu.1
  have strict : F (0,r) < t :=
    (me.self_of_nhds (show r ∈ Set.Ioo l h from ⟨lr,ru.trans hu.2⟩) hu ru).trans_eq eq
  have low (s) (hs : s ∈ Set.Icc q l) : F (0,s) < t :=
    lt_of_le_of_lt (mono (hs.2.trans lr.le)) strict
  have tube := tube_low low (fun s hs => hc s ⟨hs.1,hs.2.trans hu.1.le⟩)
  have base : ContDiffAt ℝ ∞ (fun y : X => (y,t)) 0 := contDiffAt_id.prodMk contDiffAt_const
  have c : ContDiffAt ℝ ∞ (fun y : X => (g (y,t)).2) 0 := (sm.comp 0 base).snd
  have mem : ∀ᶠ y in 𝓝 (0:X), (g (y,t)).2 ∈ Set.Ioo l h :=
    c.continuousAt.eventually (isOpen_Ioo.eventually_mem (by dsimp only; rw [hg];exact hu))
  have gt : ∀ᶠ y in 𝓝 (0:X), q < (g (y,t)).2 :=
    c.continuousAt.eventually (lt_mem_nhds (by dsimp only; rw [hg];exact qu))
  refine c.congr_of_eventuallyEq ?_
  filter_upwards [me,tube,mem,gt,base.continuousAt.eventually ri] with y he hy i a e
  change Tilt.Graph F (g (y,t)) = (y,t) at e
  have e₁ : (g (y,t)).1 = y := congrArg Prod.fst e
  have e₂ : F (g (y,t)) = t := congrArg Prod.snd e
  have root : F (y,(g (y,t)).2) = t := by
    rw [show (y,(g (y,t)).2) = g (y,t) by exact Prod.ext e₁.symm rfl,e₂]
  exact local_root a i root he hy

variable {x₀ : Arr p} {D : Rows n p}

def centeredRank (Y : Rows n p) (x₀ : Arr p) (z : Arr p × ℝ) := rank Y (x₀+z.1) z.2

theorem smooth_cross (eq : scatterAt Y x₀ = gram D)
    (ctrl : Tilt.Central n D q η T t)
    (smooth : ∀ r,0 < r → ContDiffAt ℝ ∞ (centeredRank Y x₀) (0,r)) :
    ContDiffAt ℝ ∞ (fun x => crossing Y x q t) x₀ := by
  let u := cut n D q t
  let F := centeredRank Y x₀
  have idle : (fun r => F (0,r)) = cdfAt n D := by
    funext r
    simp only [F,centeredRank,add_zero,rank_gram eq]
  have hf := smooth u (ctrl.gate.qp.trans ctrl.interior)
  have up : 0 < fderiv ℝ F (0,u) (0,1) := by
    have line : HasDerivAt (fun r : ℝ => ((0:Arr p),r)) (0,1) u :=
      (hasDerivAt_const u (0:Arr p)).prodMk (hasDerivAt_id' u)
    have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
    change HasDerivAt (fun r => F (0,r)) (fderiv ℝ F (0,u) (0,1)) u at d
    rw [idle] at d
    have v := Tilt.slope_lower ctrl.gate ctrl.low ctrl.high d
    exact pos_of_mul_pos_right (ctrl.gate.qp.trans_le v)
      (Winner.inv_pos ctrl.gate.ep ctrl.gate.tp).le
  have atcut : F (0,u) = t := (congrFun idle u).trans ctrl.eq
  have m : Monotone (fun r => F (0,r)) := by rw [idle];exact Tilt.cdf_mono n ctrl.gate.safeX
  have c := branch_smooth ctrl.interior atcut hf up m
    (fun s h => (smooth s (ctrl.gate.qp.trans_le h.1)).continuousAt)
  have sub : ContDiffAt ℝ ∞ (fun y => y-x₀) x₀ := contDiffAt_id.sub contDiffAt_const
  have z : ContDiffAt ℝ ∞ (fun y => firstCross F y q t) (x₀-x₀) := by simpa
  have h : ContDiffAt ℝ ∞ (fun y => firstCross F (y-x₀) q t) x₀ :=
    ContDiffAt.comp (g := fun y => firstCross F y q t) (f := fun y => y - x₀) x₀ (show ContDiffAt ℝ ∞ (fun y => firstCross F y q t)
      ((fun y => y-x₀) x₀) from z) sub
  simpa only [Function.comp_def,F,firstCross,centeredRank,crossing,show ∀ y : Arr p,x₀+(y-x₀)=y from fun y => by abel] using h

end HD44.Six.Counts.SparseRank.TrialPoly
