import HD44.XFSum
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

def polyPart (P : RowLaw p) (w : Tuple p → ℂ) (X : Rows n p) :=
  ∑ g,w g * ∏ i,(centered P X (slot g i):ℂ)

theorem part_bdd (P : RowLaw p) (n : ℕ) [NeZero n] (w : Tuple p → ℂ) :
    Bdd (fun X : Rows n p => polyPart P w X) :=
  Bdd.sum (fun g => (Bdd.const (w g)).mul
    (Bdd.prod (fun i => cast_bdd (centered_bd P n (slot g i))) univ)) univ

theorem power_avg (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    (w : Tuple p → ℂ) (l : ℕ) :
    (∫ X,rawWave P n θ d X * polyPart P w X ^ l ∂sample P n) =
      polyPower P n θ d w l := by
  let F := fun (f : Fin l → Tuple p) (X : Rows n p) =>
    (∏ i,w (f i)) * (rawWave P n θ d X * ∏ i,(centered P X (place f i):ℂ))
  have hi (f : Fin l → Tuple p) (_ : f ∈ univ) : Integrable (F f) (sample P n) :=
    (((wave_bd P n θ d).mul (Bdd.prod (fun i =>
      cast_bdd (centered_bd P n (place f i))) univ)).int _).const_mul _
  have eq (X : Rows n p) : rawWave P n θ d X * polyPart P w X ^ l =
      ∑ f : Fin l → Tuple p,F f X := by
    have tmp : polyPart P w X ^ l =
        ∏ _i : Fin l,∑ g,w g * ∏ i,(centered P X (slot g i):ℂ) := by
      simp [polyPart]
    rw [tmp,Fintype.prod_sum,mul_sum]
    apply sum_congr rfl
    intro f _
    unfold F place
    rw [Fintype.prod_sigma,prod_mul_distrib]
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ hi]
  simp only [F,polyPower,marked,integral_const_mul]

theorem pow_bdd (bf : Bdd f) (l : ℕ) : Bdd (fun x => f x ^ l) := by
  induction l with
  | zero => simpa using Bdd.const (Ω:=Ω) 1
  | succ l ih => simpa only [pow_succ] using ih.mul bf

theorem partial_bdd (bf : Bdd f) (N : ℕ) :
    Bdd (fun x => MarkLF.expPartial N (f x)) := by
  simp only [MarkLF.expPartial,div_eq_mul_inv]
  exact Bdd.sum (fun l => (pow_bdd bf l).mul (Bdd.const _)) _

theorem finite_avg (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    (w : Tuple p → ℂ) (N : ℕ) :
    (∫ X,rawWave P n θ d X * MarkLF.expPartial N (polyPart P w X) ∂sample P n) =
      finiteWave P n θ d w N := by
  simp only [MarkLF.expPartial,mul_sum,←mul_assoc,div_eq_mul_inv]
  rw [integral_finset_sum _ (fun l _ =>
    (((wave_bd P n θ d).mul (pow_bdd (part_bdd P n w) l)).int _).mul_const _)]
  simp only [integral_mul_const,power_avg,finiteWave,div_eq_mul_inv]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
