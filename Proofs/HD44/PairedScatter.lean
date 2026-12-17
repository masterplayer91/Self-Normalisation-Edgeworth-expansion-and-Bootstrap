import HD44.SecondCut
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Tilt
open Wild45 (W₁ W₂)
variable {V : ℝ}

/-- The two actual moments suffice if the exponential base has room
for extrapolation. The comparison is stated in terms of derivatives. -/
def PairScatter (Y : Rows n p) (F : Mat p) (q a A V : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
  ∀ G : Mat p, (∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram (trim Y) i j / n) →
  ∀ r ∈ ({3,21/5} : Set ℝ),
  |fittedDeriv Y q a r I - meanPart Y G I (cut n (trim Y) q a) r| ≤
    min 1 (√V + ∑ j ∈ I, √(columnCost Y j)) * cover (table F q) (A/20) I

theorem pair_price_le (ne : I.Nonempty) (an : 0 ≤ A) :
    5 * cover (table F q) (A/20) I ≤ cover (table F q) (A/4) I := by
  unfold cover
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  have l : (5:ℝ) ≤ 5^I.card := le_self_pow₀ (by norm_num) ne.card_pos.ne'
  exact (mul_le_mul_of_nonneg_right l (by positivity : 0 ≤ (A/20)^I.card)).trans_eq
    (by rw [← mul_pow];congr 1;ring)

lemma extrapolate_abs {u v w B : ℝ} (e : 3*u = 8*v - 5*w)
    (hv : |v| ≤ B) (hw : |w| ≤ B) : |u| ≤ 5*B := by
  obtain ⟨j,k⟩ := abs_le.mp hv
  obtain ⟨l,m⟩ := abs_le.mp hw
  rw [abs_le]
  constructor <;> linarith

theorem two_scatter (h : Tilt.Central n (trim Y) q η T a) (an : 0 ≤ A)
    (pair : PairScatter Y F q a A V) (hr : r ∈ ({1,3,21/5} : Set ℝ)) :
    ScatterEstimate Y F q a A V r := by
  intro I ne hi G gram
  let w := min 1 (√V + ∑ j ∈ I, √(columnCost Y j))
  let e := fun s => fittedDeriv Y q a s I - meanPart Y G I (cut n (trim Y) q a) s
  let B := w * cover (table F q) (A/20) I
  have h₁ : |e 3| ≤ B := pair I ne hi G gram 3 (by simp)
  have h₂ : |e (21/5)| ≤ B := pair I ne hi G gram (21/5) (by simp)
  have h₀ : 3*e 1 = 8*e 3 - 5*e (21/5) := by
    dsimp only [e,fittedDeriv,meanPart]
    ring
  have wn : 0 ≤ w := le_min zero_le_one (add_nonneg (sqrt_nonneg _)
    (sum_nonneg fun _ _ => sqrt_nonneg _))
  have bn : 0 ≤ B := (abs_nonneg _).trans h₁
  rw [Tilt.fitted_derivatives h r hi]
  have bnd : 5*B ≤ w * cover (table F q) (A/4) I := by
    unfold B
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (pair_price_le ne an) wn
  refine (show |e r| ≤ 5*B from ?_).trans bnd
  rcases hr with rfl|rfl|hr
  · exact extrapolate_abs h₀ h₁ h₂
  · linarith only [h₁,bn]
  · have eq : r = 21/5 := hr
    rw [eq]
    linarith only [h₂,bn]

theorem paired_fitted (h : Tilt.Central n (trim Y) q η T a) (an : 0 ≤ A)
    (pair : PairScatter Y F q a A V)
    (tests : ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let w := L*V
      let d := HD44.Six.scale J Z*V
      let z := fee M K T κ * goalRate n p
      FitEstimate ν Y F q a (a-c-w+d+z) A T κ V ∧
      FitEstimate ν Y F q a (a-c+w-d-z) A T κ V) :
    FittedResidual Y F q a A T κ M K V J Z L := by
  refine ⟨two_scatter h an pair (by simp),?_⟩
  intro ν hv
  refine ⟨two_scatter h an pair ?_,tests ν hv⟩
  obtain ⟨m₁,m₂,_,_⟩ := Wild45.actual_moments
  rcases hv with rfl|rfl
  · rw [m₁]; simp
  · rw [m₂]; simp

end SparseRank
end Counts
end HD44.Six
