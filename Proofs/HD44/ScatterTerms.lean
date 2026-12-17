import HD44.SignedMean
import HD44.ProbeTransfer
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

open Wild45 (W₁ W₂)
variable {V : ℝ}

/-- What is left of the fitted size estimate after removing the two
pure mean contractions. -/
def ScatterEstimate (Y : Rows n p) (F : Mat p) (q a A V r : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
  ∀ G : Mat p, (∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram (trim Y) i j / n) →
  |fitJet Y q a r I - meanPart Y G I (cut n (trim Y) q a) r| ≤
    min 1 (√V + ∑ j ∈ I, √(columnCost Y j)) * cover (table F q) (A/4) I

theorem scatter_suffices (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a)
    (big : meanFactor M T κ * base M T κ ≤ A/4)
    (hr : |r| ≤ 5) (rest : ScatterEstimate Y F q a A V r) :
    JetBound n F q A V (columnCost Y) (fitJet Y q a r) := by
  intro I ne hi
  obtain ⟨G,cov,main⟩ := fitted_mean_bound mn ep kp ku law fac loc lo rs design pa ne hi
  let w := min 1 (√V + ∑ j ∈ I, √(columnCost Y j))
  have wn : 0 ≤ w := le_min zero_le_one (add_nonneg (sqrt_nonneg _)
    (sum_nonneg fun _ _ => sqrt_nonneg _))
  have sub : blockScale Y I ≤ w :=
    min_le_min le_rfl (le_add_of_nonneg_left (sqrt_nonneg _))
  have bn := mul_nonneg (zero_le_one.trans (mean_room (T:=T) mn kp))
    (base_nn (M:=M) (T:=T) (κ:=κ))
  have le := add_cover (F:=F) (q:=q) (A:=A/2) ne bn
    (show meanFactor M T κ * base M T κ ≤ A/2/2 by linarith)
  have eq : A/2/2 = A/4 := by ring
  rw [eq] at le
  have h := (main r hr).trans (mul_le_mul_of_nonneg_right sub
    (cover_nn (table_nn _ _) bn _))
  have ht := (abs_sub_abs_le_abs_sub (fitJet Y q a r I)
    (meanPart Y G I (cut n (trim Y) q a) r)).trans (rest I ne hi G cov)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le wn)
  rw [mul_add]
  unfold w at *
  linarith only [ht,h]

def FittedResidual (Y : Rows n p) (F : Mat p) (q a A T κ M K V J Z L : ℝ) :=
  let w := L*V
  let d := HD44.Six.scale J Z*V
  let z := fee M K T κ * goalRate n p
  ScatterEstimate Y F q a A V 1 ∧
  ∀ ν, ν = W₁ ∨ ν = W₂ →
    let c := coeffAt ν (jetH q a) (jetG q a) Y
    ScatterEstimate Y F q a A V (Wild45.raw ν 4) ∧
    FitEstimate ν Y F q a (a-c-w+d+z) A T κ V ∧
    FitEstimate ν Y F q a (a-c+w-d-z) A T κ V

theorem complete_fit_size (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a)
    (big : meanFactor M T κ * base M T κ ≤ A/4)
    (rest : FittedResidual Y F q a A T κ M K V J Z L) :
    FittedLocal Y F q a A T κ M K V J Z L := by
  have h := fun {r : ℝ} => scatter_suffices (V:=V) (r:=r) mn ep kp ku law fac loc lo rs
    design pa big
  refine ⟨h (by norm_num) rest.1,?_⟩
  intro ν hv
  have z : |Wild45.raw ν 4| ≤ 5 := by
    obtain ⟨m₁,m₂,_,_⟩ := Wild45.actual_moments
    rcases hv with rfl|rfl
    · rw [m₁,abs_le];norm_num
    · rw [m₂,abs_le];norm_num
  exact ⟨h z (rest.2 ν hv).1,(rest.2 ν hv).2⟩

end SparseRank
end Counts
end HD44.Six
