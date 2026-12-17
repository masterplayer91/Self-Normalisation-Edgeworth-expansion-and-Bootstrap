import HD44.FittedDiagonal
import HD44.PopulationDiagonal
import HD44.RunBrackets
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

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset (Fin p)}
variable {e : Fin p → ℝ} {V S U : ℝ} {f d₀ : Sheet p}

/-- A local remainder after subtracting the Gaussian part. The signed
correction can have either sign. The cancellation test only sums the
correction, excluding the constant term. -/
structure Remainder (μ : Measure Ω) (X : Ω → Finset (Fin p)) (n : ℕ) (F : Mat p)
    (q A T κ V : ℝ) (e : Fin p → ℝ) (f : Sheet p) (S : ℝ) where
  corr : Sheet p
  zero : corr ∅ = 0
  major : ∀ I, I.Nonempty → I.card ≤ order n p →
    |corr I| ≤ cover (table F q) (A/2) I
  compare : ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    (∀ j ∈ I, A^I.card * losses V e j ≤ 1) →
    |(μ.real {x | I ⊆ X x} - f I) - corr I| ≤ localError n F q A T κ V e I
  cancellation : |partialSum corr univ (order n p)| ≤ S

omit [NeZero p] in
theorem add_cover (ne : I.Nonempty) (zn : 0 ≤ Z) (room : Z ≤ A/2) :
    cover (table F q) Z I + cover (table F q) (A/2) I ≤ cover (table F q) A I := by
  have an := zn.trans room
  unfold cover
  rw [←add_mul]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  have l : (2:ℝ) ≤ 2^I.card := le_self_pow₀ (by norm_num) ne.card_pos.ne'
  have h := pow_le_pow_left₀ zn room I.card
  have eq : (2:ℝ)^I.card*(A/2)^I.card = A^I.card := by rw [←mul_pow];congr 1;ring
  linarith only [h,(mul_le_mul_of_nonneg_right l (pow_nonneg an _)).trans_eq eq]

def Remainder.test (d : Remainder μ X n F q A T κ V e f S)
    (zn : 0 ≤ Z) (room : Z ≤ A/2) (unit : f ∅ = 1)
    (maj : ∀ I, I.card ≤ order n p → |f I| ≤ cover (table F q) Z I)
    (sum : |partialSum f univ (order n p) - a| + S ≤ U) :
    BlockTest μ X n F q A T κ V e a U where
  f I := f I + d.corr I
  unit := by rw [unit,d.zero,add_zero]
  major := by
    intro I hi
    rcases eq_empty_or_nonempty I with rfl|ne
    · rw [d.zero,add_zero]
      simpa only [cover,card_empty,pow_zero] using maj ∅ hi
    exact (abs_add_le _ _).trans ((add_le_add (maj I hi) (d.major I ne hi)).trans
      (add_cover ne zn room))
  estimate := by
    intro I ne hi active
    rw [←sub_sub]
    exact d.compare I ne hi active
  sum := by
    have eq : partialSum (fun I => f I + d.corr I) univ (order n p) - a =
        (partialSum f univ (order n p) - a) + partialSum d.corr univ (order n p) := by
      simp only [partialSum,layer,sum_add_distrib,mul_add];ring
    rw [eq]
    exact (abs_add_le _ _).trans ((add_le_add le_rfl d.cancellation).trans sum)

theorem fitted_test {ν : ProbabilityMeasure ℝ} (mn : 0 ≤ M) (ep : 0 < η)
    (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (design : Mill.design P M Y) (pa : padded η a)
    (room : fittedBase M T κ ≤ A/2)
    (d : Remainder (sample ν n) (runFlags Y q t) n F q A T κ V (columnCost Y)
      (hits (trim Y) (root (trim Y) q a)) (S*V)) :
    TestAt ν Y F q A T κ V t a S := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed r.small design mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨unit,sum,maj⟩ := fitted_diagonal mn ep kp ku law fac loc lo rs cl pa
  have fn : 0 ≤ fittedBase M T κ :=
    mul_nonneg (add_nonneg zero_le_one (block_price_nn kp)) base_nn
  exact ⟨d.test fn room unit maj (by rw [sum,sub_self,abs_zero,zero_add])⟩

theorem population_test (kp : 0 < κ) (ku : 0 < K) (ep : 0 < η)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (pos : located p q η δ K) (r : Regime n p M κ) (ca : Winner.central η a)
    (big : exp 4 ≤ A)
    (d : Remainder μ X n F q A T κ (goalRate n p) (fun _ => 0)
      (joint (table F (Winner.inverse (rowsOf F) a))) (S*goalRate n p)) :
    Nonempty (BlockTest μ X n F q A T κ (goalRate n p) (fun _ => 0)
      a ((price K T (exp 4)+S)*goalRate n p)) := by
  obtain ⟨_,value,maj⟩ := population_diagonal kp ku ep law fac loc pos r ca
  refine ⟨d.test zero_le_one (by linarith [two_le big]) ?_ ?_ ?_⟩
  · rw [←population_hits law.std fac];simp [hits]
  · intro I _
    simpa only [cover,one_pow,one_mul] using maj I
  · rw [add_mul];exact add_le_add value le_rfl

end SparseRank
end Counts
end HD44.Six
