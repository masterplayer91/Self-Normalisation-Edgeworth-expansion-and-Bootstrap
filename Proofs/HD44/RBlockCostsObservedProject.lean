import HD44.RBlockCostsObservedWords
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
theorem cov_origin (p : ℕ) (r : ℝ) : toCov p (0,r) = (0,r) := rfl

theorem cov_axis (i : Coord p) (a : ℝ) :
    toCov p (basisVec (covar i),a) = (basisVec i,a) := by
  refine Prod.ext ?_ rfl
  funext j
  change basisVec (covar i) (covar j) = basisVec i j
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  simp [basisVec,covar]

theorem cov_off (s : Slot p) (hs : ∀ i, s ≠ covar i) :
    toCov p (basisVec s,0) = 0 := by
  refine Prod.ext ?_ rfl
  funext i
  exact if_neg (hs i)

theorem sum_coordinates (X : Slot p → ℝ) (off : ∀ s, (∀ i, s ≠ covar i) → X s = 0) :
    ∑ i,X i = ∑ i : Coord p,X (covar i) := by
  have hi : Function.Injective (covar (p:=p)) := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    simpa [covar] using h
  rw [←sum_image hi.injOn]
  refine (sum_subset (subset_univ _) ?_).symm
  intro s _ hs
  exact off s (fun i hi => hs (mem_image.mpr ⟨i,mem_univ _,hi.symm⟩))

theorem cov_drop (sm : ContDiffAt ℝ ∞ g (0,r))
    (s : Slot p) (hs : ∀ i, s ≠ covar i) (q : ℝ)
    (J : Slot p → ℝ) (jn : ∀ i,0 ≤ J i) (k : ℕ) (b : Bool) :
    (frame q J jn).cost (0,r) k b (along (basisVec s,0) (g ∘ toCov p)) = 0 := by
  have a := along_linear (toCov p) (0,r) (basisVec s,0) (f:=g) sm
  rw [cov_off s hs] at a
  have z : along (0:Spec p) g ∘ (toCov p) = fun _ => 0 := by funext x;simp [along]
  rw [z] at a
  rw [(frame q J jn).congr (0,r) k b a, Jet.Frame.zero_cost]

def projected (q : ℝ) (J : Slot p → ℝ) (jn : ∀ i,0 ≤ J i) :=
  frame q (fun i : Coord p => J (covar i)) (fun i => jn (covar i))

/-- The unused third and fourth moment axes contribute exactly zero to
all derivative sums of a covariance-only function. -/
theorem projected_cost (sm : ContDiffAt ℝ ∞ g (0,r)) (q : ℝ)
    (J : Slot p → ℝ) (jn : ∀ i,0 ≤ J i) (k : ℕ) (b : Bool) :
    (frame q J jn).cost (0,r) k b (g ∘ toCov p) =
    (projected q J jn).cost (0,r) k b g := by
  let d := frame q J jn
  induction k generalizing b g with
  | zero => rfl
  | succ k ih =>
    rw [Jet.Frame.cost,Jet.Frame.cost,Fintype.sum_option,Fintype.sum_option]
    congr 1
    congr 1
    · have hv := along_linear (toCov p) (0,r) (0,q⁻¹) (f:=g) sm
      rw [cov_origin] at hv
      erw [d.congr (0,r) k b hv,d.congr (0,r) k false hv,ih (smooth_along sm _) b,
        ih (smooth_along sm _) false]
      rfl
    rw [sum_coordinates _ (by
      intro s hs
      erw [cov_drop sm s hs q J jn k b,cov_drop sm s hs q J jn k false,mul_zero,add_zero])]
    apply sum_congr rfl
    intro i _
    have hi := along_linear (toCov p) (0,r) (basisVec (covar i),0) (f:=g) sm
    rw [cov_axis] at hi
    erw [d.congr (0,r) k b hi,d.congr (0,r) k false hi,ih (smooth_along sm _) b,
      ih (smooth_along sm _) false]
    rfl

end Observed
end Cubic
end Osc
end HD44.Six
