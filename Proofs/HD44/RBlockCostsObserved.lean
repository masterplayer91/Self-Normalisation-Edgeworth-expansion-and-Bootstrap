import HD44.RBlockCostsObservedMarked
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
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
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows p p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

open TrialPoly (Arr Coord Spec basisVec covar marking marking_nn stretched)
variable {a₀ : ℝ} {f g : Spec p → ℝ} {z₀ : Spec p} {J : Slot p → ℝ} {jn : ∀ i, 0 ≤ J i}

open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
/-- Observed moment charts can have p rows even when p exceeds n. The
Gram rescaling and the covariance coordinate change cancel before the
derivative bound. The rate and the cutoff still use the original n. -/
theorem observed_minor (eq : scatter P n x₀ = gram D) (h : Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p)
    (jets : I.Nonempty → MinorWords n D q t I B) (r : Fin p) (ha : 0 ≤ a) :
    let y := (x₀,cut n D q t)
    let d := frame q (mark r a) (mark_nn r ha)
    let U := obsCharge n D q t (costPrice T B) (pulse r a) I
    d.cost y 4 true (rankMinor P n I) ≤ U ∧
      Dsize n p * TrialPoly.horizontal d y 2 (rankMinor P n I) ≤ U * q^2 := by
  dsimp only
  rcases eq_empty_or_nonempty I with e|ne
  · subst I
    have b : rankMinor P n ∅ = fun _ => 1 := by funext y; simp [rankMinor,hits]
    have hf : ∀ v : Space p, along v (fun _ => 1) = fun _ => 0 := by
      intro v
      funext w
      rw [along,fderiv_const_apply,ContinuousLinearMap.zero_apply]
    rw [b,TrialPoly.constant_cost]
    simp [TrialPoly.horizontal,hf,Jet.Frame.zero_cost,obsCharge,diagonal_empty,sq_nonneg]
  rw [(observed_transfer eq h hi (mark r a) (mark_nn r ha) 4).1,
    (observed_transfer eq h hi (mark r a) (mark_nn r ha) 2).2]
  exact ⟨observed_marked h loc bp hi ne (jets ne) r ha,
    observed_horizontal h loc bp hi ne (jets ne) r ha⟩

theorem observed_minor_zero (eq : scatter P n x₀ = gram D) (h : Central n D q η T t)
    (loc : Location n p q T) (bp : 1 ≤ B) (hi : I.card ≤ order n p)
    (jets : I.Nonempty → MinorWords n D q t I B) :
    let y := (x₀,cut n D q t)
    let d := frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
    let U := obsCharge n D q t (costPrice T B) (fun _ => 0) I
    d.cost y 4 true (rankMinor P n I) ≤ U ∧
      Dsize n p * TrialPoly.horizontal d y 2 (rankMinor P n I) ≤ U * q^2 := by
  have a : mark (0:Fin p) 0 = fun _ => 0 := by funext i;simp [mark]
  have b : pulse (0:Fin p) 0 = fun _ => 0 := by funext i;simp [pulse]
  simpa only [a,b] using observed_minor eq h loc bp hi jets (0:Fin p) (le_refl 0)

end Observed
end Cubic
end Osc
end HD44.Six
