import HD44.BlockSystem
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

def orth (G : Mat p) (I : Finset (Fin p)) (σ : I → Bool) (t : Vec p) :=
  {x : Vec p | ∀ j ∈ I, t j < signVec I σ j * G.mulVec x j}

def normalMass (G : Mat p) (I : Finset (Fin p)) (σ : I → Bool) (t z : Vec p) :=
  (freq p).real {x | ∀ j ∈ I,t j < signVec I σ j * (G.mulVec x j + z j)}

def basis (i : Fin p) : Vec p := fun j => if j=i then 1 else 0

theorem orth_meas (G : Mat p) (I : Finset (Fin p)) (σ : I → Bool) (t : Vec p) :
    MeasurableSet (orth G I σ t) := by
  have e : orth G I σ t = ⋂ j ∈ I,{x : Vec p | t j < signVec I σ j * G.mulVec x j} := by
    ext;simp [orth]
  rw [e];exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt measurable_const (measurable_const.mul (obs_meas G j))

theorem pull_mean (sys : System F Q I (Dsize n p) R κ)
    (σ : I → Bool) (t : Vec p) (js : List (Fin p)) (x : Vec p) :
    mixed (normalMass sys.G I σ t) (js.map basis) (sys.G.mulVec x) =
      mixed (translate (orth sys.G I σ t)) (js.map sys.axis) x := by
  induction js generalizing x with
  | nil =>
    simp only [List.map_nil,mixed,normalMass,translate,orth,Set.mem_setOf_eq,mulVec_add,Pi.add_apply]
    simp_rw [add_comm (sys.G.mulVec x _)]
  | cons j js ih =>
    have e (u : ℝ) : sys.G.mulVec x + u • basis j = sys.G.mulVec (x + u • sys.axis j) := by
      ext i;rw [sys.move,Pi.add_apply,Pi.smul_apply,basis,smul_eq_mul];split <;> simp
    simp only [List.map_cons,mixed,slope,e,ih]

theorem normal_derivative (sys : System F Q I (Dsize n p) R κ)
    (σ : I → Bool) (t : Vec p) (j : Fin p) (js : List (Fin p)) :
    HasDerivAt (fun u : ℝ => mixed (normalMass sys.G I σ t) (js.map basis) (u • basis j))
      (mixed (normalMass sys.G I σ t) ((j::js).map basis) 0) 0 := by
  have a := derivative (orth_meas sys.G I σ t) (sys.safe (j::js)) 0
  have e (u : ℝ) : u • basis j = sys.G.mulVec (0 + u • sys.axis j) := by
    ext i;rw [sys.move,mulVec_zero,Pi.zero_apply,zero_add,Pi.smul_apply,basis,smul_eq_mul];split <;> simp
  have z := pull_mean sys σ t (j::js) 0
  rw [mulVec_zero] at z
  simp_rw [z,e,pull_mean sys]
  exact a

theorem actual_estimate (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (ne : I.Nonempty)
    (sys : System F Q I (Dsize n p) R κ) (σ : I → Bool) (t : Vec p)
    (le : ∀ j ∈ I, q-s/√(Dsize n p) ≤ t j)
    (js : List (Fin p)) (len : js.length = m) :
    |mixed (normalMass sys.G I σ t) (js.map basis) 0| ≤
      11 * charge m T κ (2/κ) * √(Dsize n p)^m *
        (exp 1 * shiftBase T κ (R^2/κ) s)^I.card * joint (table F q) I := by
  have e := pull_mean sys σ t js 0
  rw [mulVec_zero] at e
  rw [e]
  exact moved_jets kp law fac loc ne σ sys.row
    (fun x hx j hj => (le j hj).trans_lt (hx j hj)) (orth_meas _ _ _ _)
    (by positivity) (sys.safe js) (by simpa)

end Counts
end HD44.Six
