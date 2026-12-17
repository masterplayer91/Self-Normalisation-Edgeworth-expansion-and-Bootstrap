import HD44.ObsPolyAssembly
import HD44.TrialPolyGraph
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}


abbrev Space (p : ℕ) := (Slot p → ℝ) × ℝ

def residual (P : RowLaw p) (n : ℕ) (q a : ℝ) (z : Space p) :=
  cdf n (scatter P n z.1) z.2 + correctionAt P n q a z.1

def shiftedLevel (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) :=
  levelAt n (scatter P n x) q (a-correctionAt P n q a x)

theorem level_as_crossing (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) :
    shiftedLevel P n q a x = TrialPoly.firstCross (residual P n q a) x q a := by
  unfold shiftedLevel levelAt TrialPoly.firstCross residual
  simp only [sub_lt_iff_lt_add]

theorem level_exact (eq : scatter P n x₀ = gram D) :
    shiftedLevel P n q a x₀ = cut n D q (a-correctionAt P n q a x₀) := by
  rw [shiftedLevel,eq,level_gram]

theorem smooth_level [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀)) :
    ContDiffAt ℝ ∞ (shiftedLevel P n q a) x₀ := by
  have sm := block_regular h.gate.safeX h.reg
  have hc := smooth_correction eq h sm (event_regular h.gate.safeX h.reg)
  let f := fun x => (scatter P n x,a-correctionAt P n q a x)
  let r := fun z : CovArray p × ℝ => levelAt n (sym z.1) q z.2
  have e : ContDiffAt ℝ ∞ r (f x₀) := by
    dsimp [f]; rw [eq]; exact smooth_level_at h' sm
  have d := e.comp x₀ (show ContDiffAt ℝ ∞ f x₀ from
    (smooth_scatter P n).contDiffAt.prodMk (contDiffAt_const.sub hc))
  simpa only [shiftedLevel,Function.comp_def,f,r,sym_scatter] using d

theorem residual_smooth [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a) (rp : 0 < r) :
    ContDiffAt ℝ ∞ (residual P n q a) (x₀,r) := by
  have sm := block_regular h.gate.safeX h.reg
  have hc := smooth_correction eq h sm (event_regular h.gate.safeX h.reg)
  have hr := smooth_rank_chart sm rp
  let F := fun z : Space p => ((scatter P n z.1 - gram D,(0:ℝ)),z.2)
  have sf : ContDiffAt ℝ ∞ F (x₀,r) :=
    ((((smooth_scatter P n).contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const).prodMk
      contDiffAt_const).prodMk contDiffAt_snd
  have fr : F (x₀,r) = (0,r) := by simp [F,eq,Prod.mk_zero_zero]
  rw [←fr] at hr
  have c := hr.comp (x₀,r) sf
  unfold residual
  apply ContDiffAt.add
  case hg => exact hc.comp (x₀,r) contDiffAt_fst
  simpa only [F,Function.comp_def,ranking,add_sub_cancel,sym_scatter,sub_zero,
    show ∀ x,gram D + (scatter P n x - gram D) = scatter P n x from fun x => by abel] using c

theorem residual_graph [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀)) :
    ∀ᶠ x in 𝓝 x₀, residual P n q a (x,shiftedLevel P n q a x) = a := by
  have l := smooth_level eq h h'
  have c : ContinuousAt (fun y => (y,shiftedLevel P n q a y)) x₀ :=
    continuousAt_id.prodMk_nhds l.continuousAt
  have b : q < shiftedLevel P n q a x₀ := by rw [level_exact eq];exact h'.interior
  have g := residual_smooth eq h (h.gate.qp.trans b)
  have hc := (g.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)
  filter_upwards [l.continuousAt.eventually (lt_mem_nhds b),c.eventually hc] with y hy cy
  have d : ContinuousAt (residual P n q a) (y,shiftedLevel P n q a y) := cy.continuousAt
  change q < shiftedLevel P n q a y at hy
  rw [level_as_crossing] at d hy ⊢
  exact TrialPoly.crossing_eq h.gate.qp hy d

theorem residual_slope [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀)) :
    q ≤ Winner.inverseCost η T * vert (residual P n q a) (x₀,shiftedLevel P n q a x₀) := by
  rw [level_exact eq]
  let u := cut n D q (a-correctionAt P n q a x₀)
  have line : HasDerivAt (fun s : ℝ => (x₀,s)) (0,1) u :=
    (hasDerivAt_const u x₀).prodMk (hasDerivAt_id' u)
  have hf := residual_smooth eq h (h.gate.qp.trans h'.interior)
  have d := (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt u line
  change HasDerivAt (fun r => cdf n (scatter P n x₀) r + correctionAt P n q a x₀)
    (vert (residual P n q a) (x₀,u)) u at d
  simp only [eq,cdf_gram] at d
  have e := d.sub_const (correctionAt P n q a x₀)
  simp only [add_sub_cancel_right] at e
  exact Tilt.slope_lower h'.gate h'.low h'.high e

end Observed
end Cubic
end Osc
end HD44.Six
