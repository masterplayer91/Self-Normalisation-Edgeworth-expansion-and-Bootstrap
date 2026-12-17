import HD44.GaussianHits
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

omit [NeZero p] in
theorem finite_remainder {w : Finset (Fin p) → ℝ} (hw : ∀ B, 0 ≤ w B)
    (k : ℕ) (kp : 0 < k) :
    |avoid w univ - partialSum (joint w) univ k| ≤ layer (joint w) univ k := by
  have e (m : ℕ) : partialSum (joint w) univ m =
      avoid w univ + (-1 : ℝ)^m * remMass w univ m := by
    induction m with
    | zero => simp [partialSum,rem_init]
    | succ m ih =>
      unfold partialSum at ih ⊢
      rw [sum_range_succ,ih,←rem_add,pow_succ]
      ring
  rw [e,sub_add_cancel_left,abs_neg,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,abs_of_nonneg (rem_nn hw _ _)]
  cases k with
  | zero => omega
  | succ m => rw [←rem_add]; exact le_add_of_nonneg_right (rem_nn hw _ _)

def mask (Y : Rows n p) (u : ℝ) (z : Vec n) :=
  univ.filter fun j => u < |linCol Y j z|

omit [NeZero p] [NeZero n] in
theorem mask_meas (Y : Rows n p) (u : ℝ) (B : Finset (Fin p)) :
    MeasurableSet (mask Y u ⁻¹' {B}) := by
  let f := fun j => {z | u < |linCol Y j z|}
  have e : mask Y u ⁻¹' {B} = ⋂ j, (if j ∈ B then f j else (f j)ᶜ) := by
    ext z
    simp only [Set.mem_preimage,Set.mem_singleton_iff,Finset.ext_iff,mask,mem_filter,
      mem_univ,true_and,Set.mem_iInter]
    exact forall_congr' fun j => by by_cases h : j ∈ B <;> simp [f,h]
  rw [e]
  apply MeasurableSet.iInter
  intro j
  have h : MeasurableSet (f j) := measurableSet_lt measurable_const
    ((show Measurable (linCol Y j) by unfold linCol; fun_prop).abs)
  split
  · exact h
  · exact h.compl

omit [NeZero p] [NeZero n] in
theorem bonferroni (sy : safe Y) (u : ℝ) (kp : 0 < k) :
    |cubeRank Y u - partialSum (hits Y u) univ k| ≤ layer (hits Y u) univ k := by
  let w := patterns (stdPi (Fin n)) (mask Y u)
  have eq : joint w = hits Y u := by
    funext J
    unfold w
    rw [patterns_joint _ _ (mask_meas Y u)]
    unfold hits
    congr 1
    ext z
    simp [Finset.subset_iff,mask]
  have av : avoid w univ = cubeRank Y u := by
    unfold w
    rw [patterns_avoid _ _ (mask_meas Y u)]
    unfold cubeRank
    rw [if_neg (not_exists.mpr sy)]
    change (stdPi (Fin n)).real _ = (stdPi (Fin n)).real {z | ∀ j, |linCol Y j z| ≤ u}
    congr 1
    ext z
    simp [mask,filter_eq_empty_iff]
  rw [←eq,←av]
  exact finite_remainder (fun _ => measureReal_nonneg) k kp

end SparseRank
end Counts
end HD44.Six
