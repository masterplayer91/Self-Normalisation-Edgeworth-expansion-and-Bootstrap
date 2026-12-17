import HD44.XCDiff
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}


open TrialPoly (entryD basisVec covar)
variable {ι : Type} [Fintype ι] {f : (Slot p → ℝ) → ℝ}

variable {B : ℝ}
def GoodPath (n : ℕ) (f : (Slot p → ℝ) → ℝ) (x : Slot p → ℝ) (A : ℝ) :=
  ∀ t ∈ unitSeg, MassSmooth n f (path x t) A

theorem along_sum (g : (Fin (k+1) → Slot p) → ℝ) (hb : 0 ≤ B)
    (xb : ∀ j, |x j| ≤ B) (hm : √(Dsize n p) * ∑ w, |g w| ≤ A) :
    √(Dsize n p) * (∑ u : Fin k → Slot p, |∑ j, x j * g (Fin.cons j u)|) ≤ B*A := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hm hb)
  rw [mul_left_comm, ←complete_words (fun w => |g w|)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  rw [mul_sum]
  apply sum_le_sum; intro u _
  rw [mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum; intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (xb j) (abs_nonneg _)

theorem first_displacement (ap : 0 ≤ A) (hb : 0 ≤ B) (xb : ∀ j, |x j| ≤ B)
    (good : GoodPath n f x A) (ht : t ∈ unitSeg) (hk : k ≤ 3) :
    √(Dsize n p) * (∑ u, |entryD f (path x t) k u - entryD f (-x) k u|) ≤ B*A := by
  have v := sum_disp (fun u r => entryD f (path x r) k u) (flow f x k)
    (mul_nonneg hb ap) (sqrt_nonneg (Dsize n p))
    (fun _ hr u => flow_deriv u (good _ hr).1)
    (fun r hr => along_sum (entryD f (path x r) (k+1)) hb xb ((good _ hr).2 k hk)) ht
  simpa only [path_zero] using v

theorem first_shift (ap : 0 ≤ A) (hb : 0 ≤ B) (xb : ∀ j, |x j| ≤ B)
    (good : GoodPath n f x A) (hk : k ≤ 3) :
    √(Dsize n p) * (∑ u, |entryD f 0 k u - entryD f (-x) k u|) ≤ B*A := by
  simpa only [path_one] using first_displacement ap hb xb good
    (show 1 ∈ unitSeg from ⟨zero_le_one,le_rfl⟩) hk

theorem second_shift (ap : 0 ≤ A) (hb : 0 ≤ B) (xb : ∀ j, |x j| ≤ B)
    (good : GoodPath n f x A) (hk : k ≤ 2) :
    √(Dsize n p) * (∑ u, |entryD f 0 k u - flow f x k u 0 - entryD f (-x) k u|) ≤
      B*(B*A) := by
  have v := sum_disp (fun u r => entryD f (path x r) k u - r * flow f x k u 0)
    (fun u r => flow f x k u r - flow f x k u 0)
    (mul_nonneg hb (mul_nonneg hb ap)) (sqrt_nonneg (Dsize n p))
    (fun r hr u => by
      simpa only [one_mul] using (flow_deriv u (good _ hr).1).sub
        ((hasDerivAt_id' r).mul_const (flow f x k u 0)))
    (fun r hr => by
      have h := along_sum (fun w => entryD f (path x r) (k+1) w - entryD f (-x) (k+1) w)
        hb xb (first_displacement ap hb xb good hr (by omega))
      simpa only [flow,mul_sub,sum_sub_distrib,path_zero] using h)
    (show 1 ∈ unitSeg from ⟨zero_le_one,le_rfl⟩)
  simpa only [path_one,path_zero,one_mul,zero_mul,sub_zero] using v

end HD44.Six.Counts.SparseRank.Pop
