import SelfNormalized.Section825RunDiff
import SelfNormalized.Section825RunSolo
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

variable [NeZero p]

def rowAmp (x : Fin p→ℝ) := 1+rawSize x
theorem rowAmp_le (x : Fin p→ℝ) (j : Fin p) : |x j| ≤ rowAmp x := by
  have l : |x j| ≤ rawSize x := Finset.le_sup' (fun i=>|x i|) (Finset.mem_univ j)
  unfold rowAmp
  linarith
theorem rowAmp_nn (x : Fin p→ℝ) : 0≤rowAmp x :=
  (abs_nonneg _).trans (rowAmp_le x (Classical.arbitrary _))

def freqAmp (z : RankPlane p) := 1 + (∑ j,|z.1 j|) + ∑ j, |z.2 j|
omit [NeZero p] in
theorem freqAmp_ge (z : RankPlane p) : 1≤freqAmp z := by
  unfold freqAmp
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem slot_le (x : Fin p→ℝ) (k : ℕ) (z : degreeSlots p k → ℝ) :
    |∑ j,z j * rawFeature p 4 j x| ≤ (∑ j, |z j|)*rowAmp x^k := by
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro j _
  have e := (Finset.mem_filter.mp j.property).2
  rw [abs_mul,rawFeature,Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine le_trans ?_ (congrArg (fun j:ℕ=>rowAmp x^j) e).le
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod (fun _ _=>abs_nonneg _) ?_
  intro i _
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (rowAmp_le x i) _

theorem low_slots (x : Fin p→ℝ) (z : RankPlane p) (n : ℕ) :
    let s := (∑ j,z.1 j * rawFeature p 4 j x)/√(n:ℝ)
    let t := (∑ j,z.2 j * rawFeature p 4 j x)/(n:ℝ)
    let H := freqAmp z * rowAmp x / √(n:ℝ)
    |s| ≤ H ∧ |t| ≤ H^2 := by
  intro s t H
  have m := freqAmp_ge z
  unfold s t H
  rw [abs_div,abs_div,abs_of_nonneg (sqrt_nonneg (n:ℝ)),abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ)≤n),
    div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow]
  constructor
  · refine div_le_div_of_nonneg_right ((slot_le x 1 z.1).trans ?_) (sqrt_nonneg _)
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (by unfold freqAmp; linarith [show 0≤∑ j, |z.2 j| by positivity]) (rowAmp_nn x)
  refine div_le_div_of_nonneg_right ((slot_le x 2 z.2).trans ?_) (Nat.cast_nonneg _)
  have l : (∑ j, |z.2 j|) ≤ freqAmp z := le_add_of_nonneg_left (by positivity)
  exact mul_le_mul_of_nonneg_right (l.trans (by nlinarith only [m])) (sq_nonneg _)

theorem scaled_row_price (law : ν=runOneLaw ∨ ν=runTwoLaw)
    (x : Fin n→Fin p→ℝ) (i : Fin n) (z : RankPlane p) :
    let J := degreeSlots p 1
    let K := degreeSlots p 2
    let v := scaled J K n z
    let A := fun α=>planeTransform ν α (rawFeature p 4) x (Finset.univ.erase i) J K v
    ‖A 1-A 0‖ ≤ 60000*(freqAmp z * rowAmp (x i) / √(n:ℝ))^3 := by
  intro J K v A
  let H:=freqAmp z * rowAmp (x i) / √(n:ℝ)
  change ‖A 1-A 0‖ ≤ 60000*H^3
  rcases le_total H 1 with h|h
  · unfold A v
    rw [scaled_difference]
    obtain ⟨hs,ht⟩:=low_slots (x i) z n
    refine (row_difference law _ _).trans ?_
    rw [abs_mul,←sq_abs ((∑ j : K,z.2 j * rawFeature p 4 j (x i))/(n:ℝ))]
    have hn : 0≤H := (abs_nonneg _).trans hs
    have z1 := pow_le_pow_left₀ (abs_nonneg _) hs 3
    have z2 := mul_le_mul hs ht (abs_nonneg _) hn
    have z3 := pow_le_pow_left₀ (abs_nonneg _) ht 2
    have z4 := mul_le_of_le_one_right (show 0≤H^3 by positivity) h
    unfold H at *
    linarith only [z1,z2,z3,z4]
  have a : ‖A 1‖ ≤ 1 := plane_norm ν ⟨zero_le_one,le_rfl⟩ _ _ _ _ _ _
  have b : ‖A 0‖ ≤ 1 := plane_norm ν ⟨le_rfl,zero_le_one⟩ _ _ _ _ _ _
  refine (norm_sub_le ..).trans ?_
  linarith only [a,b,pow_le_pow_left₀ zero_le_one h 3]
end SelfNormalized.TwoRunBounds
end
