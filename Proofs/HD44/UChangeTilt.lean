import HD44.PopRetScore
import HD44.TiltPayment
import HD44.TiltTensor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W : ℝ}
variable {P Q : RowLaw p} {θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}


/-- Each score is bounded by clipping, with no rate assumption. -/
theorem score_bdd (n : ℕ) [NeZero n] (θ : Vec p) : BD (score n θ) := by
  have h (j : Fin p) : BD (fun x : Vec p => clip n x j) :=
    ⟨(measurable_pi_apply j).comp clip_meas, HD44.Six.cutoff n p,
      cut_pos.le, fun x => cap_core cut_pos.le (x j)⟩
  have b := BD.sum univ fun j => (BD.const (θ j)).mul (h j)
  simpa only [score,div_eq_mul_inv] using b.mul (BD.const (√(n:ℝ))⁻¹)

def sumScore (n : ℕ) (θ : Vec p) (x : Rows n p) := ∑ i,score n θ (x i)

theorem sumScore_bdd (n : ℕ) [NeZero n] (θ : Vec p) : BD (sumScore n θ) :=
  bd_total (Y:=fun _ : Fin n => score n θ) fun _ => score_bdd n θ

theorem sample_tilt (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ)) :
    sample Q n = (sample P n).tilted (sumScore n θ) := by
  have h := tilt_pi (rep n P) (fun _ => score n θ) (fun _ => score_bdd n θ)
  have eq' : (fun _ : Fin n => (Q:Measure (Vec p))) =
      (fun i : Fin n => (rep n P i:Measure (Vec p)).tilted (score n θ)) :=
    funext fun _ => eq
  change Measure.pi (fun _ : Fin n => (Q:Measure (Vec p))) = _
  rw [eq']
  exact h.symm

theorem sumScore_Z (P : RowLaw p) (n : ℕ) [NeZero n] (θ : Vec p) :
    Z (sample P n) (sumScore n θ) = Z (P:Measure (Vec p)) (score n θ) ^ n := by
  have h := productZ (rep n P) (fun _ => score n θ)
  simp only [rep,prod_const,card_univ,Fintype.card_fin] at h
  exact h

theorem doubleScore_Z (P : RowLaw p) (n : ℕ) [NeZero n] (θ : Vec p) :
    Z (sample P n) (fun x => 2*sumScore n θ x) =
      (∫ x, exp (2*score n θ x) ∂(P:Measure (Vec p))) ^ n := by
  have h := productZ (rep n P) (fun _ x => 2*score n θ x)
  have e : Mill.total (fun _ : Fin n => fun x => 2*score n θ x) =
      (fun x => 2*sumScore n θ x) := by
    funext x
    simp only [Mill.total,sumScore,mul_sum]
  simp only [rep,e,prod_const,card_univ,Fintype.card_fin] at h
  exact h

/-- IID exponential change of measure, valid also for the totalized
Bochner integral. -/
theorem change_score (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (f : Rows n p → ℂ) :
    (Z (P:Measure (Vec p)) (score n θ))^n • (∫ x, f x ∂sample Q n) =
      ∫ x, exp (∑ i,score n θ (x i)) • f x ∂sample P n := by
  rw [sample_tilt eq,←sumScore_Z]
  exact Uniform.Cubic.remove_density (sumScore_bdd n θ) f

end HD44.Six.Osc.Retain
