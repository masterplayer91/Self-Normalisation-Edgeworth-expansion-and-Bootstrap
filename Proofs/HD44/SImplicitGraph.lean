import HD44.SImplicitWords
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Osc.Cubic.Observed.Implicit
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction Counts.SparseRank Counts.SparseRank.Tilt
open Steps Counts.SparseRank.Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k d m l : ℕ}
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {ι ι' : Type} [Fintype ι] [Fintype ι']
variable {x : X} {v : V} {f : X × V → ℝ}
variable {B C A q s r a T η : ℝ}


open Canon
open TrialPoly (basisVec pulse)
variable {D : Rows m p} {P : RowLaw p} {I : Finset (Fin p)} {x₀ : Slot p → ℝ}
  {L : Fin d → Fin p → Params p} {j : Fin p} {sn : 0 ≤ s}
variable [NeZero n] [NeZero p]

variable [NeZero m]

def branch (P : RowLaw p) (n : ℕ) [NeZero n] (q a : ℝ) (z : Canon.Input p) :=
  levelAt n (append (scatter P n z.1) z.2) q a

theorem idle (Q : CovArray p) : append Q 0 = Q := by
  funext i j
  simp [append]

theorem branch_zero (eq : scatter P n x₀ = gram D) :
    branch P n q a (x₀,0) = cut n D q a := by
  rw [branch,idle,eq,level_gram]

theorem rank_smooth (eq : scatter P n x₀ = gram D)
    (sm : BlockRegular n (gram D)) (rp : 0 < r) :
    ContDiffAt ℝ ∞ (Canon.rank P n) ((x₀,0),r) := by
  let y : Canon.Full p := ((x₀,0),r)
  let F := fun u : Canon.Full p => ((Canon.moved P n u - gram D,(0:ℝ)),u.2)
  have s : ContDiffAt ℝ ∞ F y :=
    ((((smooth_append P n).contDiffAt.comp y contDiffAt_fst).sub contDiffAt_const).prodMk
      contDiffAt_const).prodMk contDiffAt_snd
  have e : F y = (0,r) := by
    simp only [F,y,Canon.moved,Canon.raw,idle,eq,sub_self];rfl
  have h : ContDiffAt ℝ ∞ (ranking n (gram D)) (F y) := by
    rw [e];exact smooth_rank_chart sm rp
  have h' := h.comp y s
  have g : (ranking n (gram D) ∘ F) = Canon.rank P n := by
    funext u
    simp only [ranking,Function.comp_def,F,add_sub_cancel,add_sub_cancel_left,
      sub_zero,Canon.rank,Canon.moved,Canon.raw,sym_append,sym_scatter]
  rw [g] at h'
  exact h'

theorem branch_smooth (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) :
    ContDiffAt ℝ ∞ (branch P n q a) (x₀,0) := by
  let F := fun z : Canon.Input p => (append (scatter P n z.1) z.2,a)
  let r := fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2
  let t := (x₀,(0:Params p))
  have e : F t = (gram D,a) := by simp only [F,t,idle,eq]
  have s : ContDiffAt ℝ ∞ r (F t) := by rw [e]; exact smooth_level_at ctrl sm
  have b := s.comp t (show ContDiffAt ℝ ∞ F t from
    (smooth_append P n).contDiffAt.prodMk contDiffAt_const)
  simpa only [Function.comp_def,F,r,branch,sym_append,sym_scatter] using b

theorem gauss_smooth (eq : scatter P n x₀ = gram D)
    (ev : EventRegular n (gram D)) (rp : 0 < r) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (Canon.gauss P n false I) ((x₀,0),r) := by
  let y : Canon.Full p := ((x₀,0),r)
  let G := fun z : Canon.Full p => (scatter P n z.1.1,z.2,z.1.2)
  have g : ContDiffAt ℝ ∞ G y :=
    ((smooth_scatter P n).contDiffAt.comp y contDiffAt_fst.fst).prodMk
      (contDiffAt_snd.prodMk contDiffAt_fst.snd)
  have e : G y = (gram D,r,0) := by simp only [G,y,eq]
  have h : ContDiffAt ℝ ∞ (eventAt I) (G y) := by
    rw [e];exact ev _ rp I hi
  have h' := h.comp y g
  have g' : (eventAt I ∘ G) = Canon.gauss P n false I := by
    funext u
    simp [Function.comp_def,eventAt,G,Canon.gauss,Canon.moved,Canon.raw,sym_scatter]
    rw [sym_scatter]
  rw [g'] at h'
  exact h'

theorem branch_near (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) :
    ∀ᶠ y in 𝓝 (x₀,(0:Params p)), Canon.rank P n (y,branch P n q a y) = a := by
  have b := branch_smooth eq ctrl sm
  have c : ContinuousAt (fun y => (y,branch P n q a y)) (x₀,0) :=
    continuousAt_id.prodMk_nhds b.continuousAt
  have h : q < branch P n q a (x₀,0) := by rw [branch_zero eq];exact ctrl.interior
  have d := rank_smooth eq sm (ctrl.gate.qp.trans h)
  have hc := (d.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [b.continuousAt.eventually (lt_mem_nhds h),c.eventually hc] with y hy cy
  exact TrialPoly.crossing_eq (F:=Canon.rank P n) ctrl.gate.qp hy cy.continuousAt

theorem slope (eq : scatter P n x₀ = gram D)
    (ctrl : Central n D q η T a) (sm : BlockRegular n (gram D)) :
    q ≤ Winner.inverseCost η T * vert (Canon.rank P n) ((x₀,0),cut n D q a) := by
  let u := cut n D q a
  let x : Canon.Input p := (x₀,0)
  have line : HasDerivAt (fun s : ℝ => (x,s)) (0,1) u :=
    (hasDerivAt_const u x).prodMk (hasDerivAt_id' u)
  have hf := rank_smooth eq sm (ctrl.gate.qp.trans ctrl.interior)
  have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
  change HasDerivAt (fun r => Canon.rank P n (x,r)) (vert (Canon.rank P n) (x,u)) u at d
  have e : (fun r => Canon.rank P n (x,r)) = cdfAt n D := by
    funext r
    simp only [Canon.rank,Canon.moved,Canon.raw,x,idle,eq,cdf_gram]
  rw [e] at d
  exact Tilt.slope_lower ctrl.gate ctrl.low ctrl.high d

end HD44.Six.Osc.Cubic.Observed.Implicit
