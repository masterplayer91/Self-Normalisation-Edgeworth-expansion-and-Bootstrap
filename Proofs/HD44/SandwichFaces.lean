import HD44.FaceSum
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

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

def failures (D G : Fin p → Ω → ℝ) (x : Ω) :=
  univ.filter fun j => G j x < D j x

theorem none_iff (D G : Fin p → Ω → ℝ) (x : Ω) :
    failures D G x = ∅ ↔ ∀ j, D j x ≤ G j x := by
  simp [failures,filter_eq_empty_iff]

theorem failures_meas {D G : Fin p → Ω → ℝ} (dm : ∀ j, Measurable (D j))
    (gm : ∀ j, Measurable (G j)) (I : Finset (Fin p)) :
    MeasurableSet (failures D G ⁻¹' {I}) := by
  let f := fun j => {x | G j x < D j x}
  have e : failures D G ⁻¹' {I} = ⋂ j, (if j ∈ I then f j else (f j)ᶜ) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Finset.ext_iff,failures,mem_filter,
      mem_univ,true_and,Set.mem_iInter]
    exact forall_congr' fun j => by by_cases h : j ∈ I <;> simp [f,h]
  rw [e]
  apply MeasurableSet.iInter
  intro j
  have h : MeasurableSet (f j) := measurableSet_lt (gm j) (dm j)
  split
  · exact h
  · exact h.compl

def numer (D : Rows n p) (j : Fin p) := |∑ i, D i j| / √(n:ℝ)
def boundAt (D : Rows n p) (q t : ℝ) (j : Fin p) :=
  cut n D q t * columnNorm D j / √(n:ℝ)

theorem clear_condition (ctrl : Control Y q η T δ) (pa : padded η t) :
    flags Y q t = ∅ ↔ ∀ j, numer Y j ≤ boundAt Y q t j := by
  rw [ctrl.flags_eq pa]
  simp only [filter_eq_empty_iff,mem_univ,true_implies,not_lt]
  apply forall_congr'
  intro j
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have cp : 0 < columnNorm Y j :=
    lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (ctrl.gate.safeX j))
  unfold component numer boundAt
  rw [abs_div,abs_of_pos cp,div_le_iff₀ cp,div_le_div_iff_of_pos_right (sqrt_pos.2 np)]

def columnShift (Y : Rows n p) (q H V : ℝ) (j : Fin p) :=
  min 1 (H*(V + columnCost Y j)) / q

def runNumer (Y : Rows n p) (j : Fin p) (z : Vec n) := numer (weighted (trim Y) z) j

def moved (Y : Rows n p) (q H V s : ℝ) (G : Fin p → Vec n → ℝ) (j : Fin p) (z : Vec n) :=
  G j z + s*columnShift Y q H V j

def nearFaces (Y : Rows n p) (q t H V : ℝ) (G : Fin p → Vec n → ℝ) (z : Vec n) :=
  ∀ j, |boundAt (weighted (trim Y) z) q t j - G j z| ≤ columnShift Y q H V j

theorem sandwich {x₀ : Vec n} (ctrl : Control (weighted (trim Y) x₀) q η T δ) (pa : padded η t)
    {G : Fin p → Vec n → ℝ} (near : nearFaces Y q t H V G x₀) :
    (failures (runNumer Y) (moved Y q H V (-1) G) x₀ = ∅ → runFlags Y q t x₀ = ∅) ∧
    (runFlags Y q t x₀ = ∅ → failures (runNumer Y) (moved Y q H V 1 G) x₀ = ∅) := by
  unfold runFlags
  rw [clear_condition ctrl pa,none_iff,none_iff]
  unfold moved runNumer
  constructor
  · intro m j;linarith only [m j,(abs_le.mp (near j)).1]
  · intro m j;linarith only [m j,(abs_le.mp (near j)).2]

/-- The fitted probability estimate will only be applied to displaced polynomial faces.
The error of the approximation to the random cutoff is paid once per experiment. -/
structure RunPoly (ν : ProbabilityMeasure ℝ) (Y : Rows n p) (F : Mat p)
    (q a t A H T κ V s : ℝ) where
  G : Fin p → Vec n → ℝ
  measurable : ∀ j, Measurable (G j)
  error : (sample ν n).real {z | ¬ nearFaces Y q t H V G z} ≤ H*V
  blocks : FaceEstimate (sample ν n) (failures (runNumer Y) (moved Y q H V s G))
    n F q A T κ V (columnCost Y) (fittedApprox ν Y q a t)

end SparseRank
end Counts
end HD44.Six
