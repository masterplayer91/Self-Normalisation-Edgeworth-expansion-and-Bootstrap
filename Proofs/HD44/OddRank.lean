import HD44.SparseInverse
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

def missed (Y : Rows n p) (u : ℝ) (k : ℕ) :=
  remMass (patterns (stdPi (Fin n)) (mask Y u)) univ k

theorem integral_missed (Y : Rows n p) (u : ℝ) (k : ℕ) :
    Integrable (fun z => remCount k (mask Y u z).card) (stdPi (Fin n)) ∧
    (∫ z, remCount k (mask Y u z).card ∂(stdPi (Fin n))) = missed Y u k := by
  let f := fun B : Finset (Fin p) => (mask Y u ⁻¹' {B}).indicator
    (fun _ => remCount k B.card)
  have hf (B) : Integrable (f B) (stdPi (Fin n)) :=
    (integrable_const _).indicator (mask_meas _ _ _)
  have eq : (fun z => remCount k (mask Y u z).card) = fun z => ∑ B, f B z := by
    funext z
    rw [sum_eq_single_of_mem (mask Y u z) (mem_univ _)]
    · simp [f]
    intro B _ ne
    simp [f,Ne.symm ne]
  rw [eq]
  refine ⟨integrable_finset_sum _ fun i _ => hf i,?_⟩
  rw [integral_finset_sum _ fun i _ => hf i]
  unfold missed remMass patterns
  apply sum_congr rfl
  intro B _
  rw [univ_inter]
  unfold f
  rw [integral_indicator_const _ (mask_meas Y u B),smul_eq_mul]

theorem missed_anti (Y : Rows n p) (st : s ≤ t) (k : ℕ) :
    missed Y t k ≤ missed Y s k := by
  obtain ⟨si,se⟩ := integral_missed Y s k
  obtain ⟨ti,te⟩ := integral_missed Y t k
  rw [←se,←te]
  apply integral_mono ti si
  intro z
  have sub : mask Y t z ⊆ mask Y s z := by
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,st.trans_lt (mem_filter.mp hj).2⟩
  have le := card_le_card sub
  change remCount k (mask Y t z).card ≤ remCount k (mask Y s z).card
  unfold remCount
  split_ifs with a b b
  · exact le_rfl
  · positivity
  · exact (a (Nat.eq_zero_of_le_zero (le.trans_eq b))).elim
  · exact Nat.cast_le.mpr (Nat.choose_le_choose k (Nat.sub_le_sub_right le 1))

theorem odd_identity (sy : safe Y) (u : ℝ) (odd : Odd k) :
    partialSum (hits Y u) univ k = cubeRank Y u - missed Y u k := by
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
  have e (m : ℕ) : partialSum (joint w) univ m =
      avoid w univ + (-1 : ℝ)^m * remMass w univ m := by
    induction m with
    | zero => simp [partialSum,rem_init]
    | succ m ih =>
      unfold partialSum at ih ⊢
      rw [sum_range_succ,ih,←rem_add,pow_succ]
      ring
  rw [←eq,e,av,odd.neg_one_pow,neg_one_mul,sub_eq_add_neg]
  rfl

theorem sparse_secant (sy : safe Y) (st : s ≤ t) :
    cubeRank Y t - cubeRank Y s ≤ sparse Y t - sparse Y s := by
  rw [sparse,sparse,odd_identity sy _ (odd_order n p),odd_identity sy _ (odd_order n p)]
  linarith only [missed_anti Y st (order n p)]

theorem sparse_mono (sy : safe Y) : Monotone (sparse Y) := by
  intro s t st
  exact sub_nonneg.mp ((sub_nonneg.mpr (cube_mono Y sy st)).trans (sparse_secant sy st))

theorem Control.exact_secant (h : Control Y q η T δ) (st : s ≤ t)
    (lo : η/4 ≤ cubeRank Y s) (hi : cubeRank Y t ≤ 1-η/4) :
    q*(t-s) ≤ Winner.inverseCost η T * (sparse Y t - sparse Y s) :=
  (h.gate.secant st lo hi).trans (mul_le_mul_of_nonneg_left
    (sparse_secant h.gate.safeX st) (Winner.inv_pos h.gate.ep h.gate.tp).le)

end SparseRank
end Counts
end HD44.Six
