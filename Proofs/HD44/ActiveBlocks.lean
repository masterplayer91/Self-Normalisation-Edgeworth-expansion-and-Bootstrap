import HD44.SparseFlags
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {V S target : ℝ} {e : Fin p → ℝ}

theorem order_le_depth : order n p ≤ depth n := by
  let m := ⌈2*log n / log 2⌉₊
  have pn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have a : 2*log n ≤ (m:ℝ)*log 2 :=
    (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mp (Nat.le_ceil _)
  have v : 2*log n ≤ 4*(m:ℝ) := by
    linarith only [a,mul_le_mul_of_nonneg_left
      (show log 2 ≤ 4 by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
      (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have r : exp (-(4*(m:ℝ))) ≤ goalRate n p := by
    apply le_trans _ rate_min
    rw [exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by positivity)
    simpa only [two_mul,exp_add,exp_log pn,sq] using Real.exp_le_exp.mpr v
  rw [←rate_eq,←Real.exp_log (eps_pos (n:=n) (p:=p)),←exp_nat_mul,exp_le_exp] at r
  apply (order_bounds n p).2.trans
  apply Nat.succ_le_succ
  apply Nat.ceil_le.mpr
  unfold logInv
  push_cast at r
  change _ ≤ (m:ℝ)
  linarith

theorem active_small (big : exp 4 ≤ A) (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (ne : I.Nonempty) (active : ∀ j ∈ I, A^I.card * losses V e j ≤ 1) :
    I.card ≤ order n p := by
  obtain ⟨j,hj⟩ := ne
  by_contra! h
  have ht : 1 < exp 4 := one_lt_exp_iff.mpr (by norm_num)
  have pp : (exp 4)^(order n p) < A^I.card :=
    (pow_lt_pow_right₀ ht h).trans_le (pow_le_pow_left₀ (exp_nonneg _) big _)
  have le := mul_le_mul_of_nonneg_left (rv.trans (le_add_of_nonneg_right (en j)))
    (pow_nonneg ((exp_nonneg _).trans big) I.card)
  have lt := mul_lt_mul_of_pos_right pp (goal_pos (n:=n) (p:=p))
  rw [mul_comm ((exp 4)^_)] at lt
  exact (not_lt.mpr (active j hj)) (order_rate.trans_lt (lt.trans_le le))

def truncateAt (n : ℕ) (f : Sheet p) : Sheet p :=
  fun I => if I.card ≤ order n p then f I else 0

theorem truncation_sum (f : Sheet p) :
    collect n (truncateAt n f) = partialSum f univ (order n p) := by
  unfold collect partialSum
  have sub : range (order n p+1) ⊆ range (depth n+1) :=
    range_mono (Nat.succ_le_succ order_le_depth)
  rw [←sum_subset sub (f:=fun k => (-1:ℝ)^k * layer (truncateAt n f) univ k) (by
    intro k _ hk
    have ub : order n p < k := by simp only [mem_range] at hk;omega
    change (-1:ℝ)^k * layer (truncateAt n f) univ k = 0
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    intro I hi
    exact if_neg (by rw [(mem_powersetCard.mp hi).2];omega))]
  apply sum_congr rfl
  intro k hk
  apply congrArg (fun z => (-1:ℝ)^k * z)
  exact sum_congr rfl fun I hi => if_pos
    ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk)))

/-- The remaining signed comparison is on individual active intersections.
The last field concerns a finite coefficient sum only. -/
structure BlockTest (μ : Measure Ω) (X : Ω → Finset (Fin p)) (n : ℕ) (F : Mat p)
    (q A T κ V : ℝ) (e : Fin p → ℝ) (target loss : ℝ) where
  f : Sheet p
  unit : f ∅ = 1
  major : ∀ I, I.card ≤ order n p → |f I| ≤ cover (table F q) A I
  estimate : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    (∀ j ∈ I, A^I.card * losses V e j ≤ 1) →
    |μ.real {x | I ⊆ X x} - f I| ≤ localError n F q A T κ V e I
  sum : |partialSum f univ (order n p) - target| ≤ loss

theorem two_le (big : exp 4 ≤ A) : 2 ≤ A := by linarith [add_one_le_exp (4:ℝ)]

def BlockTest.extend (big : exp 4 ≤ A) (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (tail : ∀ j, 1 < A * losses V e j → μ.real {x | j ∈ X x} ≤ A * gaussTail q)
    (xm : ∀ J, MeasurableSet (X ⁻¹' {J}))
    (d : BlockTest μ X n F q A T κ V e target S) :
    LocalExpansion μ n F q A T κ V e where
  X := X
  measurable := xm
  f := truncateAt n d.f
  unit := by simp [truncateAt,d.unit]
  major := by
    intro I _
    unfold truncateAt
    split
    · exact d.major I (by assumption)
    · rw [abs_zero];exact cover_nn (table_nn _ _) ((exp_nonneg _).trans big) _
  one := tail
  local_estimate := by
    intro I ne _ active
    have h := active_small big rv en ne active
    rw [truncateAt,if_pos h]
    exact d.estimate I ne h active

theorem BlockTest.bound (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (fac : Factor P F) (loc : Location n p q T) (big : exp 4 ≤ A)
    (rv : goalRate n p ≤ V) (en : ∀ j, 0 ≤ e j)
    (sum : ∑ j, expenses F q A j * e j ≤ V)
    (tail : ∀ j, 1 < A * losses V e j → μ.real {x | j ∈ X x} ≤ A * gaussTail q)
    (xm : ∀ J, MeasurableSet (X ⁻¹' {J}))
    (d : BlockTest μ X n F q A T κ V e target S) :
    |μ.real {x | X x = ∅} - target| ≤ combined A K T * V + S := by
  let g := d.extend big rv en tail xm
  have s : |partialSum g.f univ (depth n) - target| ≤ S := by
    change |collect n (truncateAt n d.f) - target| ≤ S
    rw [truncation_sum];exact d.sum
  have z := (g.layers kp ku law fac loc (two_le big) rv en sum s).bound
  change |μ.real {x | (univ ∩ X x).card = 0} - target| ≤ _ at z
  simpa only [univ_inter,Finset.card_eq_zero] using z

end SparseRank
end Counts
end HD44.Six
