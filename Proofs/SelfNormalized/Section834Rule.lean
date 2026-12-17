import SelfNormalized.Section833Assembly
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

/- Definitions from Self_Normalized_Bootstrap.lean, lines 324–337,
342–347, 361–363, 367–368, 376–401 and 407–408, in a new namespace. -/
abbrev Rows (n p : ℕ) := Fin n → Fin p → ℝ
abbrev RowLaw (p : ℕ) := ProbabilityMeasure (Fin p → ℝ)
abbrev Resampling (n p : ℕ) := Rows n p → Set (Rows n p) → ℝ

inductive Target where
  | upper
  | absolute
  deriving DecidableEq

def columnNorm {n p} (x : Rows n p) (j : Fin p) : ℝ :=
  Real.sqrt (∑ i, (x i j)^2)

def component {n p} (x : Rows n p) (j : Fin p) : ℝ :=
  (∑ i, x i j) / columnNorm x j

def coordScore (s : Target) (t : ℝ) : ℝ :=
  match s with | .upper => t | .absolute => |t|

def maximum {n p} [NeZero p] (s : Target) (x : Rows n p) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => coordScore s (component x j))

def centered {n p} (x : Rows n p) : Rows n p :=
  fun i j => x i j - (∑ k, x k j) / (n : ℝ)

def weighted {n p} (x : Rows n p) (w : Fin n → ℝ) : Rows n p :=
  fun i j => w i * x i j
def wild {n p} (ν : ProbabilityMeasure ℝ) : Resampling n p :=
  fun x A => ((Measure.pi (fun _ : Fin n => (ν : Measure ℝ)))
    {w | weighted (centered x) w ∈ A}).toReal

def cutoff {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (b : ℝ) : ℝ :=
  sInf {t | b ≤ K x {y | maximum s y ≤ t}}

def direct {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (a : ℝ) : Prop :=
  maximum s x ≤ cutoff K s x a

def outerCoverage {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (b : ℝ) : ℝ :=
  K x {y | maximum s y ≤ cutoff K s y b}

def calibratedLevel {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (η a : ℝ) : ℝ := by
  classical
  let A := {b ∈ Set.Icc (η/2) (1-η/2) | a ≤ outerCoverage K s x b}
  exact if A.Nonempty then sInf A else 1-η/2

def double {n p} [NeZero p] (K : Resampling n p)
    (s : Target) (x : Rows n p) (η a : ℝ) : Prop :=
  direct K s x (calibratedLevel K s x η a)

def wildSingle {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) := @direct n p _ (wild ν)
def wildDouble {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) := @double n p _ (wild ν)

variable [NeZero p]
def first (ν : ProbabilityMeasure ℝ) (x : Rows n p) (t : ℝ) :=
  wild ν x {y | maximum .upper y ≤ t}

def again (ν : ProbabilityMeasure ℝ) (x : Rows n p) :=
  outerCoverage (wild ν) .upper x

def draw (x : Rows n p) (w : Fin n → ℝ) := weighted (centered x) w

theorem rule_identity (ν : ProbabilityMeasure ℝ) (x : Rows n p) (η a : ℝ) :
    wildDouble ν .upper x η a ↔ doubleEvent (first ν x) (again ν x) η a (maximum .upper x) := by
  classical
  simp only [wildDouble,double,direct,calibratedLevel,cutoff,first,again,doubleEvent]

theorem scoreBound (x : Rows n p) : |maximum .upper x| ≤ (n:ℝ) := by
  have v (j : Fin p) : |component x j| ≤ (n:ℝ) := by
    unfold component
    have nn : 0 ≤ columnNorm x j := Real.sqrt_nonneg _
    by_cases a : columnNorm x j = 0
    · simp [a]
    rw [abs_div,abs_of_nonneg nn,div_le_iff₀ (lt_of_le_of_ne nn (Ne.symm a))]
    refine (abs_sum_le_sum_abs ..).trans ?_
    have sm (i : Fin n) : |x i j| ≤ columnNorm x j := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (f:=fun l => x l j ^ 2)
        (fun l _ => sq_nonneg _) (mem_univ i))
    exact (sum_le_sum (fun i (_:i∈univ) => sm i)).trans_eq (by simp)
  obtain ⟨j,_,h⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α:=Fin p))
    (fun j => coordScore .upper (component x j))
  unfold maximum
  rw [h]
  exact v j

theorem first_mono (ν : ProbabilityMeasure ℝ) (x : Rows n p) : Monotone (first ν x) := by
  intro t u tu
  exact measureReal_mono (μ:=sample ν n) (show
    {w | maximum .upper (draw x w) ≤ t} ⊆ {w | maximum .upper (draw x w) ≤ u}
    from fun w h => le_trans h tu)

theorem cuts (ν : ProbabilityMeasure ℝ) (x : Rows n p) {b : ℝ} (bp : 0 < b) (bu : b ≤ 1) :
    {t | b ≤ first ν x t}.Nonempty ∧ BddBelow {t | b ≤ first ν x t} := by
  constructor
  · refine ⟨(n:ℝ),?_⟩
    have eq : {w | maximum .upper (draw x w) ≤ (n:ℝ)} = Set.univ :=
      Set.eq_univ_of_forall fun w => (abs_le.mp (scoreBound (draw x w))).2
    change b ≤ (sample ν n).real {w | maximum .upper (draw x w) ≤ (n:ℝ)}
    rwa [eq,measureReal_univ_eq_one]
  · refine ⟨-(n:ℝ),fun t h => ?_⟩
    apply le_of_not_gt
    intro y
    have eq : {w | maximum .upper (draw x w) ≤ t} = ∅ := by
      ext w
      simp only [Set.mem_setOf_eq,Set.mem_empty_iff_false,iff_false]
      exact not_le.mpr (lt_of_lt_of_le y (abs_le.mp (scoreBound (draw x w))).1)
    change b ≤ (sample ν n).real {w | maximum .upper (draw x w) ≤ t} at h
    rw [eq,measureReal_empty] at h
    exact (not_lt.mpr h) bp

#print axioms rule_identity
#print axioms cuts
end OrdinaryWildThreeHalves.Calibration.Endpoints
