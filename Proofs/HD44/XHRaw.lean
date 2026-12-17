import HD44.XRWave
import HD44.XHSlot
import HD44.XHDual
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open Mill Correction Osc.Cubic.Observed
variable [NeZero n] [NeZero p] [Fintype ι]

def evenWave (P : RowLaw p) (n : ℕ) (θ d : Vec p) (X : Rows n p) :=
  (rawWave P n θ d X + rawWave P n (-θ) (-d) X) / 2

theorem numArg_neg (n : ℕ) (θ d : Vec p) :
    numArg n (-θ) (-d) = -(numArg n θ d) := by
  funext i
  simp [numArg,Uniform.Cubic.pair]
  ring

theorem rawWave_bdd (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p) :
    Bdd (rawWave P n θ d) := by
  have h : rawWave P n θ d = fun X : Rows n p =>
      Complex.exp (∑ i,raw n (numArg n θ d) (X i)) := funext (rawWave_eq P θ d)
  rw [h]
  exact (Bdd.sum (h:=fun (i : Fin n) (X : Rows n p) => raw n (numArg n θ d) (X i))
      (fun i => (High.raw_bdd _ _).comp (measurable_pi_apply i)) univ).ex

theorem evenWave_bdd (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p) :
    Bdd (evenWave P n θ d) := by
  simpa only [evenWave,div_eq_mul_inv] using
    ((rawWave_bdd P n θ d).add (rawWave_bdd P n (-θ) (-d))).mul (Bdd.const (2:ℂ)⁻¹)

theorem centered_bdd (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) :
    Bdd (fun X : Rows n p => (centered P X s : ℂ)) := by
  simp_rw [←sum_slot P _ s,Complex.ofReal_sum]
  exact Bdd.sum (h:=fun (i : Fin n) (X : Rows n p) => (centeredSlot P n s (X i):ℂ))
    (fun i => (High.atSlot_bdd P n (fun _ : Unit => s) ()).comp (measurable_pi_apply i)) univ

theorem evenWave_mul (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    {g : Rows n p → ℂ} (hg : Bdd g) :
    (∫ X, evenWave P n θ d X * g X ∂sample P n) =
      ((∫ X, rawWave P n θ d X * g X ∂sample P n) +
       (∫ X, rawWave P n (-θ) (-d) X * g X ∂sample P n))/2 := by
  simp_rw [evenWave,div_mul_eq_mul_div,add_mul]
  rw [integral_div,integral_add (((rawWave_bdd P n θ d).mul hg).int _)
    (((rawWave_bdd P n (-θ) (-d)).mul hg).int _)]

theorem evenWave_marked (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p) (j : ι → Slot p) :
    (∫ X, evenWave P n θ d X * ∏ i,(centered P X (j i):ℂ) ∂sample P n) =
      (marked P n θ d j + marked P n (-θ) (-d) j)/2 :=
  evenWave_mul P n θ d (Bdd.prod (h:=fun i X => (centered P X (j i):ℂ))
    (fun i => centered_bdd P n (j i)) univ)

theorem rawWave_factor (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    (j : ι → Slot p) (z : ι → ℂ) :
    (∫ X, rawWave P n θ d X * Complex.exp (∑ i,z i * (centered P X (j i):ℂ)) ∂sample P n) =
      let b := High.collect j z
      (Uniform.Cubic.Weighted.transform (P:Measure (Vec p)) (raw n (numArg n θ d))
        (mark P n b 2) (mark P n b 3) (mark P n b 4))^n := by
  let a := numArg n θ d
  let b := High.collect j z
  have eq (X : Rows n p) (i) :
      High.slot n (High.atSlot P n j) i X = (centered P X (j i):ℂ) := by
    rw [←sum_slot P X (j i),Complex.ofReal_sum]
    rfl
  have ef : High.factor (P:Measure (Vec p)) (fun x => Complex.exp (raw n a x))
      (High.atSlot P n j) z = Uniform.Cubic.Weighted.transform (P:Measure (Vec p)) (raw n a)
      (mark P n b 2) (mark P n b 3) (mark P n b 4) := by
    unfold High.factor Uniform.Cubic.Weighted.transform
    rw [High.collect_eq]
    have q (x : Vec p) : allMark P n (High.collect j z) x =
        mark P n b 2 x + mark P n b 3 x + mark P n b 4 x := (marks_eq P n b x).symm
    simp_rw [←Complex.exp_add,q,add_assoc]
  change _ = (Uniform.Cubic.Weighted.transform _ (raw n a) (mark P n b 2) (mark P n b 3) (mark P n b 4))^n
  rw [←ef,←High.iid_factor]
  simp_rw [eq,rawWave_eq,High.numerator,Complex.exp_sum]
  rfl

theorem evenWave_factor (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    (j : ι → Slot p) (z : ι → ℂ) :
    (∫ X, evenWave P n θ d X * Complex.exp (∑ i,z i * (centered P X (j i):ℂ)) ∂sample P n) =
      let b := High.collect j z
      let X := raw n (numArg n θ d)
      let T := fun X => (Uniform.Cubic.Weighted.transform (P:Measure (Vec p)) X
        (mark P n b 2) (mark P n b 3) (mark P n b 4))^n
      (T X + T (-X))/2 := by
  have hg : Bdd (fun X : Rows n p => Complex.exp (∑ i,z i * (centered P X (j i):ℂ))) :=
    (Bdd.sum (h:=fun i X => z i * (centered P X (j i):ℂ))
      (fun i => (Bdd.const _).mul (centered_bdd P n (j i))) univ).ex
  have hn : raw n (numArg n (-θ) (-d)) = -(raw n (numArg n θ d)) := by
    rw [numArg_neg]
    funext x
    simp [raw]
  rw [evenWave_mul P n θ d hg,rawWave_factor,rawWave_factor,hn]

end HD44.Six.Counts.SparseRank.Pop
