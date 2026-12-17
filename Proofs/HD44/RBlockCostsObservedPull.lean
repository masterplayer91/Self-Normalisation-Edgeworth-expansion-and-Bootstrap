import HD44.RBlockCostsObservedProject
import HD44.RBlockCostsObservedGram
import HD44.RBlockRescale
import HD44.RLevelFaceAdd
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
theorem projected_horizontal (sm : ContDiffAt ℝ ∞ g (0,r)) (q : ℝ)
    (J : Slot p → ℝ) (jn : ∀ i,0 ≤ J i) (k : ℕ) :
    TrialPoly.horizontal (frame q J jn) (0,r) k (g ∘ toCov p) =
    TrialPoly.horizontal (projected q J jn) (0,r) k g := by
  unfold TrialPoly.horizontal
  rw [sum_coordinates _ (by
    intro s hs
    exact cov_drop sm s hs q J jn k true)]
  apply sum_congr rfl
  intro i _
  have hi := along_linear (toCov p) (0,r) (basisVec (covar i),0) (f:=g) sm
  rw [cov_axis] at hi
  erw [(frame q J jn).congr (0,r) k true hi]
  exact projected_cost (smooth_along sm _) q J jn k true

theorem translated_minor (eq : scatter P n x₀ = gram D) (I : Finset (Fin p)) :
    (fun y => rankMinor P n I ((x₀,0)+y)) = observedBlock n D I ∘ toCov p := by
  funext y
  simp only [observed_exact eq,add_sub_cancel_left,Function.comp_apply]

theorem observed_smooth (h : Central n D q η T t) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (observedBlock n D I) (0,cut n D q t) := by
  have sm := TrialPoly.block_smooth (trialOffset_eq n D)
    (TrialPoly.rescaled_safe n h.gate.safeX) (h.gate.qp.trans h.interior)
    (TrialPoly.rescaled_lift n (h.reg I hi).some)
  rw [←trial_origin n p (cut n D q t)] at sm
  exact sm.comp _ (toTrial n p).contDiff.contDiffAt

theorem observed_words (h : Central n D q η T t) (hi : I.card ≤ order n p)
    (w : MinorWords n D q t I B) :
    TrialPoly.StretchedWords n q (observedBlock n D I) (0,cut n D q t) 4
      (B^I.card * |diagonal n D q t I|) := by
  have sm := TrialPoly.block_smooth (trialOffset_eq n D)
    (TrialPoly.rescaled_safe n h.gate.safeX) (h.gate.qp.trans h.interior)
    (TrialPoly.rescaled_lift n (h.reg I hi).some)
  exact trial_words n sm w

theorem observed_transfer (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T t) (hi : I.card ≤ order n p)
    (J : Slot p → ℝ) (jn : ∀ i,0 ≤ J i) (k : ℕ) :
    let r := cut n D q t
    let d := frame q J jn
    let d' := projected q J jn
    d.cost (x₀,r) k true (rankMinor P n I) = d'.cost (0,r) k true (observedBlock n D I) ∧
    TrialPoly.horizontal d (x₀,r) k (rankMinor P n I) =
      TrialPoly.horizontal d' (0,r) k (observedBlock n D I) := by
  let r := cut n D q t
  let d := frame q J jn
  have sm := observed_smooth h hi
  have e : (x₀,(0:ℝ)) + (0,r) = (x₀,r) := by simp
  have f := translated_minor eq I
  constructor
  · have u := TrialPoly.translate_cost d (0,r) (x₀,0) k true (rankMinor P n I)
    rw [e,f] at u
    exact u.symm.trans (projected_cost sm q J jn k true)
  · have u := projected_horizontal sm q J jn k
    rw [←f] at u
    unfold TrialPoly.horizontal at u
    simp only [TrialPoly.along_translate,TrialPoly.translate_cost] at u
    simpa only [TrialPoly.horizontal,Prod.mk_add_mk,add_zero,zero_add] using u

end Observed
end Cubic
end Osc
end HD44.Six
