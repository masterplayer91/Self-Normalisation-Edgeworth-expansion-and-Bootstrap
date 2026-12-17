import HD44.JetLedger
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

variable {ν : ProbabilityMeasure ℝ}

/-- A row direction includes its 1/√n scaling because the columns of
the fitted array have length of order √n. Always apply trim first. -/
def fitFourth (Y : Rows n p) (q a : ℝ) : Sheet p := fun I =>
  ∑ i, fourth n q a (trim Y) (trim Y i) I

def fitThird (Y : Rows n p) (q a : ℝ) : Sheet p := fun I =>
  (1/2:ℝ) * ∑ i, ∑ j, pairedThird n q a (trim Y) (trim Y i) (trim Y j) I

def fitLog (Y : Rows n p) (q a : ℝ) : Sheet p := fun I =>
  ∑ i, logTerm (trim Y) q a i I

def fitJet (Y : Rows n p) (q a r : ℝ) : Sheet p := fun I =>
  r * fitFourth Y q a I + fitThird Y q a I - fitLog Y q a I

def jetG (q a : ℝ) (Y : Rows n p) := tally n (fitFourth Y q a)
def jetH (q a : ℝ) (Y : Rows n p) := jetG q a Y + tally n (fitThird Y q a)

theorem jetG_meas (q a : ℝ) : Measurable (jetG (n:=n) (p:=p) q a) := by
  have tm := Winner.trim_meas (n:=n) (p:=p)
  apply tally_meas
  intro I
  exact Finset.measurable_sum _ fun i _ =>
    fourth_meas tm ((measurable_pi_apply i).comp tm) I

theorem jetH_meas (q a : ℝ) : Measurable (jetH (n:=n) (p:=p) q a) := by
  have tm := Winner.trim_meas (n:=n) (p:=p)
  apply (jetG_meas _ _).add
  apply tally_meas
  intro I
  exact measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    third_meas tm ((measurable_pi_apply i).comp tm) ((measurable_pi_apply j).comp tm) I)

theorem fitLog_sum (Y : Rows n p) (q a : ℝ) : tally n (fitLog Y q a) = 0 := by
  unfold fitLog
  rw [tally_sum (fun i => logTerm (trim Y) q a i)]
  exact sum_eq_zero fun _ _ => logTerm_sum _ _ _ _

theorem fitJet_empty (Y : Rows n p) (q a r : ℝ) : fitJet Y q a r ∅ = 0 := by
  simp [fitJet,fitFourth,fitThird,fitLog,fourth_empty,third_empty,logTerm_empty]

theorem fitJet_sum (Y : Rows n p) (q a r : ℝ) :
    tally n (fitJet Y q a r) = jetH q a Y + (r-1)*jetG q a Y := by
  unfold fitJet jetH jetG
  rw [tally_sub,tally_add,tally_mul,fitLog_sum]
  ring

theorem fitJet_true (Y : Rows n p) (q a : ℝ) :
    tally n (fitJet Y q a 1) = jetH q a Y := by simp [fitJet_sum]

theorem fitJet_law (Y : Rows n p) (q a : ℝ) (ν : ProbabilityMeasure ℝ) :
    tally n (fitJet Y q a (Wild45.raw ν 4)) = coeffAt ν (jetH q a) (jetG q a) Y :=
  fitJet_sum _ _ _ _

/-- Population directions have a unit-scale Gaussian reference. The same
row is used four times in the first term. The second uses two independent
rows, and the sum over ordered pairs in the log expansion has n² terms. -/
def popDirection (n : ℕ) (x : Vec p) : Vec p :=
  fun j => core (cutoff n p) (x j) / √(n:ℝ)

def popJet (P : RowLaw p) (n : ℕ) (F : Mat p) (q a : ℝ) : Sheet p :=
  let X := popDirection (p:=p) n
  let μ := (P : Measure (Vec p))
  fun I => (n:ℝ)*(∫ x, fourth n q a (rowsOf F) (X x) I ∂μ) +
    ((n:ℝ)^2/2) * (∫ z, pairedThird n q a (rowsOf F) (X z.1) (X z.2) I ∂(μ.prod μ))

theorem popJet_empty (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (q a : ℝ) :
    popJet P n F q a ∅ = 0 := by simp [popJet,fourth_empty,third_empty]

theorem popDirection_meas (n p : ℕ) : Measurable (popDirection (p:=p) n) := by
  apply measurable_pi_lambda
  intro j
  exact (Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j).abs)
    measurable_const (measurable_pi_apply j)).div_const _

theorem popIntegrands (n : ℕ) [NeZero n] (F : Mat p) (q a : ℝ) (I : Finset (Fin p)) :
    Measurable (fun x => fourth n q a (rowsOf F) (popDirection n x) I) ∧
    Measurable (fun z : Vec p × Vec p =>
      pairedThird n q a (rowsOf F) (popDirection n z.1) (popDirection n z.2) I) :=
  ⟨fourth_meas measurable_const (popDirection_meas _ _) _,
    third_meas measurable_const ((popDirection_meas _ _).comp measurable_fst)
      ((popDirection_meas _ _).comp measurable_snd) _⟩

end SparseRank
end Counts
end HD44.Six
