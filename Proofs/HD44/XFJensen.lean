import HD44.XFAverage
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

variable {r s : Ω → ℝ} [Fintype ι]
theorem avg_pair (b : BD r) (d : BD s)
    (h : (∫ x, exp (2*t*r x) ∂μ) ≤ C)
    (l : (∫ x, exp (2*t*s x) ∂μ) ≤ C) :
    (∫ x, exp (t*(r x+s x)) ∂μ) ≤ C := by
  have i := ((BD.const (2*t)).mul b).ex.int μ
  have j := ((BD.const (2*t)).mul d).ex.int μ
  have v := integral_mono ((((BD.const t).mul (b.add d)).ex.int μ).const_mul 2) (ia i j)
    (fun x => show 2*exp (t*(r x+s x)) ≤ exp (2*t*r x)+exp (2*t*s x) by
      have u := sq_nonneg (exp (t*r x) - exp (t*s x))
      rw [sub_sq,sq,sq,mul_assoc] at u
      simp only [sq,←exp_add] at u
      ring_nf at u ⊢
      linarith)
  rw [integral_const_mul,integral_add i j] at v
  linarith

theorem avg_many {y : ι → Ω → ℝ} (b : ∀ i, BD (y i)) (cn : 1 ≤ C)
    (h : ∀ i,(∫ x, exp ((Fintype.card ι:ℝ)*(y i x)) ∂μ) ≤ C) :
    (∫ x, exp (∑ i,y i x) ∂μ) ≤ C := by
  cases isEmpty_or_nonempty ι with
  | inl empty => simpa using cn
  | inr ne =>
    let k : ℝ := Fintype.card ι
    have kp : 0 < k := Nat.cast_pos.mpr Fintype.card_pos
    have one : ∑ _i : ι, k⁻¹ = 1 := by
      rw [sum_const,card_univ,nsmul_eq_mul]; exact mul_inv_cancel₀ kp.ne'
    have bound (x : Ω) :
        exp (∑ i,y i x) ≤ ∑ i,k⁻¹*exp (k*y i x) := by
      have u := convexOn_exp.map_sum_le (p:=fun i => k*y i x) (fun i _ => inv_nonneg.mpr kp.le)
        one (fun i _ => Set.mem_univ _)
      simpa only [smul_eq_mul,inv_mul_cancel_left₀ kp.ne'] using u
    have i (j : ι) (_ : j ∈ univ) := (((BD.const k).mul (b j)).ex.int μ).const_mul k⁻¹
    have v := integral_mono ((BD.sum univ b).ex.int μ) (integrable_finset_sum _ i) bound
    rw [integral_finset_sum _ i] at v
    refine v.trans ((sum_le_sum (fun j _ => ?_)).trans
      (show (∑ _i : ι, k⁻¹*C) ≤ C by rw [←sum_mul, one,one_mul]))
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (h j) (by positivity)

end Annulus
end HD44.Six.Counts.SparseRank.Pop
