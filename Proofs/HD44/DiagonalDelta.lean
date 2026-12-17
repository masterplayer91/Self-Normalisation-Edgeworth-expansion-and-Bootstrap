import HD44.GaussianProbe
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

theorem tally_add (f g : Sheet p) :
    tally n (fun I => f I + g I) = tally n f + tally n g := by
  simp only [tally,partialSum,layer,sum_add_distrib,mul_add]

theorem tally_sub (f g : Sheet p) :
    tally n (fun I => f I - g I) = tally n f - tally n g := by
  simp only [tally,partialSum,layer,sum_sub_distrib,mul_sub]

theorem tally_mul (s : ℝ) (f : Sheet p) :
    tally n (fun I => s*f I) = s*tally n f := by
  simp only [tally,partialSum,layer,←mul_sum]
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem tally_sum {ι : Type*} [Fintype ι] (f : ι → Sheet p) :
    tally n (fun I => ∑ i, f i I) = ∑ i, tally n (f i) := by
  unfold tally partialSum layer
  rw [sum_comm (s:=univ)]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_sum,sum_comm]

def diagonal (n : ℕ) (D : Rows m p) (q a : ℝ) := hits D (cut n D q a)

theorem diagonal_empty (D : Rows m p) : diagonal n D q a ∅ = 1 := by
  simp [diagonal,hits]

theorem Control.diagonal_sum (ctrl : Control Y q η T δ) (pa : padded η a) :
    tally n (diagonal n Y q a) = a := (ctrl.cut_spec pa).2

theorem pop_diagonal_sum (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) (r : Regime n p M κ)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4) (pa : padded η a) :
    q ≤ cut n (rowsOf F) q a ∧ tally n (diagonal n (rowsOf F) q a) = a := by
  refine cut_of_gate (n:=n) (population_gate kp ku ep law fac loc pos) sm ?_ pa
  intro s qs
  rw [cdfAt,population_hits law.std fac]
  exact population_error ku law fac loc r qs

/-- A shift of exactly t times the outer product of row i in the Gram matrix. -/
def perturb (Y : Rows n p) (i : Fin n) (t : ℝ) : Rows n p :=
  fun l j => if l = i then √(1+t)*Y l j else Y l j

theorem perturb_gram (Y : Rows n p) (i : Fin n) (ht : 0 ≤ t) (j l : Fin p) :
    gram (perturb Y i t) j l = gram Y j l + t*Y i j*Y i l := by
  have eq (r : Fin n) : perturb Y i t r j * perturb Y i t r l =
      Y r j * Y r l + if r=i then t*Y i j*Y i l else 0 := by
    by_cases h : r = i
    · subst r
      simp only [perturb,if_true]
      calc
        _ = (√(1+t))^2 * (Y i j * Y i l) := by ring
        _ = _ := by rw [sq_sqrt (by linarith)];ring
    simp [perturb,h]
  simp [gram,eq,sum_add_distrib]

def diagNode (Y : Rows n p) (q a : ℝ) (i : Fin n) (t : ℝ) :=
  diagonal n (perturb Y i t) q a

/-- The half-square log correction. A stencil is used only where all three
diagonal nodes are normalized. The guard is automatic at regular nodes. -/
def diagDelta (Y : Rows n p) (q a : ℝ) (i : Fin n) (k : ℕ) : Sheet p :=
  let h := mesh k
  let d := diagNode Y q a i
  if tally n (d 0) = a ∧ tally n (d h) = a ∧ tally n (d (2*h)) = a then
    fun I => (2*h^2)⁻¹ * (d (2*h) I - 2*d h I + d 0 I)
  else fun _ => 0

def logTerm (Y : Rows n p) (q a : ℝ) (i : Fin n) :=
  activeLimit n (diagDelta Y q a i)

theorem logTerm_sum (Y : Rows n p) (q a : ℝ) (i : Fin n) :
    tally n (logTerm Y q a i) = 0 := by
  apply activeLimit_zero
  intro k
  unfold diagDelta
  dsimp only
  split
  · rename_i e
    rw [tally_mul,tally_add,tally_sub,tally_mul,e.1,e.2.1,e.2.2]
    ring
  simp [tally,partialSum,layer]

theorem logTerm_empty (Y : Rows n p) (q a : ℝ) (i : Fin n) :
    logTerm Y q a i ∅ = 0 := by
  apply activeLimit_empty
  intro k
  unfold diagDelta
  split
  · simp only [diagNode,diagonal_empty];ring
  rfl

end SparseRank
end Counts
end HD44.Six
