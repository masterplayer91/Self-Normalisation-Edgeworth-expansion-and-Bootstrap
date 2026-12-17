import HD44.TrialPolyJet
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

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

theorem crossing_eq {F : E × ℝ → ℝ} (qp : 0 < q) (qu : q < firstCross F x q t)
    (hc : ContinuousAt F (x,firstCross F x q t)) :
    F (x,firstCross F x q t) = t := by
  let U := {s : ℝ | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ t < F (x,r)}
  let u := sInf U
  have ne : U.Nonempty := by
    by_contra b
    have e : U = ∅ := Set.not_nonempty_iff_eq_empty.mp b
    change q < sInf U at qu
    rw [e,Real.sInf_empty] at qu
    exact not_le_of_gt qp qu.le
  have lb : q ∈ lowerBounds U := by rintro _ ⟨r,rfl,h,_⟩;exact h.le
  have a : ContinuousAt (fun r => F (x,r)) u :=
    ContinuousAt.comp (f:=fun r => (x,r)) hc (continuousAt_const.prodMk_nhds continuousAt_id)
  change F (x,u) = t
  apply le_antisymm
  · by_contra! b
    have d : ∀ᶠ r in 𝓝 u, q < r ∧ t < F (x,r) :=
      (lt_mem_nhds qu).and (a.eventually (lt_mem_nhds b))
    obtain ⟨l,h,lh,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
    obtain ⟨r,lr,ru⟩ := exists_rat_btwn lh.1
    have e : q < (r:ℝ) ∧ t < F (x,r) := s ⟨lr,ru.trans lh.2⟩
    exact not_le_of_gt ru (csInf_le ⟨q,lb⟩ (show (r:ℝ) ∈ U from ⟨r,rfl,e⟩))
  · by_contra! b
    have d : ∀ᶠ r in 𝓝 u,F (x,r) < t := a.eventually (gt_mem_nhds b)
    obtain ⟨l,h,lh,s⟩ := mem_nhds_iff_exists_Ioo_subset.mp d
    obtain ⟨r,hr,rh⟩ := exists_lt_of_csInf_lt ne lh.2
    have lr := lh.1.trans_le (csInf_le ⟨q,lb⟩ hr)
    have er : F (x,r) < t := s ⟨lr,rh⟩
    obtain ⟨r,rfl,_,e⟩ := hr
    exact not_le_of_gt e er.le

def rawRank (Y : Rows n p) (z : Spec p) := rank Y z.1 z.2

def level (Y : Rows n p) (q t : ℝ) (x : Arr p) := crossing Y x q t

theorem raw_smooth (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (rp : 0 < r) : ContDiffAt ℝ ∞ (rawRank Y) (x₀,r) := by
  have h := smooth_sum (fun I hi => block_smooth eq ctrl.gate.safeX rp (ctrl.reg I hi).some)
  let F := fun y : Spec p => (y.1 - x₀,y.2)
  have c : ContDiffAt ℝ ∞ F (x₀,r) := (contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd
  have d : ContDiffAt ℝ ∞ (centeredRank Y x₀ ∘ F) (x₀,r) :=
    ContDiffAt.comp (x₀,r) (by simpa only [F,sub_self] using h) c
  simpa only [F,Function.comp_def,centeredRank,rawRank,show ∀ y : Arr p,x₀+(y-x₀)=y from
    fun y => by abel] using d

theorem level_eq (eq : scatterAt Y x₀ = gram D) : level Y q t x₀ = cut n D q t := by
  rw [level,crossing,rank_gram eq];rfl

theorem level_smooth (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t) :
    ContDiffAt ℝ ∞ (level Y q t) x₀ :=
  smooth_cross eq ctrl (fun _ rp => smooth_sum (fun I hi =>
    block_smooth eq ctrl.gate.safeX rp (ctrl.reg I hi).some))

theorem graph_level (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t) :
    ∀ᶠ y in 𝓝 x₀, rawRank Y (y,level Y q t y) = t := by
  have l := level_smooth eq ctrl
  have c : ContinuousAt (fun y => (y,level Y q t y)) x₀ :=
    continuousAt_id.prodMk_nhds l.continuousAt
  have a : q < level Y q t x₀ := by rw [level_eq eq];exact ctrl.interior
  have h := raw_smooth eq ctrl (ctrl.gate.qp.trans a)
  have hc := (h.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [l.continuousAt.eventually (lt_mem_nhds a),c.eventually hc] with y hy cy
  exact crossing_eq (F:=rawRank Y) ctrl.gate.qp hy cy.continuousAt

theorem raw_slope (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t) :
    q ≤ Winner.inverseCost η T * vert (rawRank Y) (x₀,level Y q t x₀) := by
  rw [level_eq eq]
  let u := cut n D q t
  have line : HasDerivAt (fun s : ℝ => (x₀,s)) (0,1) u :=
    (hasDerivAt_const u x₀).prodMk (hasDerivAt_id' u)
  have hf := raw_smooth eq ctrl (ctrl.gate.qp.trans ctrl.interior)
  have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
  change HasDerivAt (rank Y x₀) (vert (rawRank Y) (x₀,u)) u at d
  rw [rank_gram eq] at d
  exact Tilt.slope_lower ctrl.gate ctrl.low ctrl.high d

end HD44.Six.Counts.SparseRank.TrialPoly
