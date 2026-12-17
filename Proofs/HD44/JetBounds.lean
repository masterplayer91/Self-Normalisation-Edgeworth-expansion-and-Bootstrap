import HD44.SignedJets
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

variable {V : ℝ} {f g : Sheet p} {e : Fin p → ℝ}

def JetBound (n : ℕ) (F : Mat p) (q A V : ℝ) (e : Fin p → ℝ) (f : Sheet p) :=
  ∀ I, I.Nonempty → I.card ≤ order n p →
    |f I| ≤ min 1 (√V + ∑ j ∈ I, √(e j)) * cover (table F q) (A/2) I

theorem JetBound.size (ap : 1 ≤ A) (h : JetBound n F q A V e f) :
    LocalSize n F q A V e f := by
  intro I ne hi
  have an := zero_le_one.trans ap
  refine (h I ne hi).trans ?_
  unfold toll
  have a1 : √V + ∑ j ∈ I, √(e j) ≤ ∑ j ∈ I, (√V + √(e j)) := by
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    exact add_le_add (le_mul_of_one_le_left (sqrt_nonneg _) (by exact_mod_cast ne.card_pos)) le_rfl
  have a2 := sum_nonneg (s:=I) (fun j _ => add_nonneg (sqrt_nonneg V) (sqrt_nonneg (e j)))
  refine mul_le_mul ((min_le_right _ _).trans (a1.trans
    (le_mul_of_one_le_left a2 (one_le_pow₀ ap)))) ?_
    (cover_nn (table_nn _ _) (by positivity) _) (mul_nonneg (pow_nonneg an _) a2)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith : A/2 ≤ A) _)
    (joint_nn (table_nn _ _) _)

theorem JetBound.major (ap : 1 ≤ A) (h : JetBound n F q A V e f)
    (ne : I.Nonempty) (hi : I.card ≤ order n p) :
    |f I| ≤ cover (table F q) (A/2) I :=
  (h I ne hi).trans (mul_le_of_le_one_left
    (cover_nn (table_nn _ _) (by linarith) I) (min_le_left _ _))

/-- One intersection probability. No hypothesis about the sum or
the calibrated random quantile is part of this test. -/
def Estimate {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → Finset (Fin p))
    (n : ℕ) (F : Mat p) (q A T κ V : ℝ) (e : Fin p → ℝ) (f : Sheet p) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    (∀ j ∈ I, A^I.card * losses V e j ≤ 1) →
    |μ.real {z | I ⊆ X z} - f I| ≤ localError n F q A T κ V e I

def addJet (f g : Sheet p) : Sheet p := fun I => f I + g I

theorem combine {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Finset (Fin p)}
    (ap : 1 ≤ A) (zn : 0 ≤ Z) (room : Z ≤ A/2)
    (unit : f ∅ = 1) (zero : g ∅ = 0)
    (major : ∀ I, I.card ≤ order n p → |f I| ≤ cover (table F q) Z I)
    (size : JetBound n F q A V e g)
    (cmp : Estimate μ X n F q A T κ V e (addJet f g))
    (sum : |tally n f + tally n g - a| ≤ u) :
    Nonempty (BlockTest μ X n F q A T κ V e a u) := by
  refine ⟨⟨addJet f g,by simp [addJet,unit,zero],?_,cmp,?_⟩⟩
  · intro I hi
    rcases eq_empty_or_nonempty I with rfl|ne
    · simpa [addJet,zero,cover] using major ∅ hi
    exact (abs_add_le _ _).trans ((add_le_add (major I hi)
      (size.major ap ne hi)).trans (add_cover ne zn room))
  · change |tally n (addJet f g) - a| ≤ u
    unfold addJet
    rwa [tally_add]

theorem cut_diagonal (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (cl : closeGram P M 4 Y) (pa : padded η a) :
    let f := hits Y (cut n Y q a)
    f ∅ = 1 ∧ partialSum f univ (order n p) = a ∧
    ∀ I, I.card ≤ order n p → |f I| ≤ cover (table F q) (fittedBase M T κ) I := by
  have r := regime mn kp (lt_min_iff.mp rs).1
  have g := (uniform_control mn ep kp ku law loc lo rs cl).cut_spec pa
  have eq : hits Y (cut n Y q a) ∅ = 1 := by simp [hits]
  refine ⟨eq,g.2,?_⟩
  intro I size
  rcases eq_empty_or_nonempty I with rfl|ne
  · rw [eq,abs_one,cover,joint_eq]
    letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
    simp
  have h := hit_cost mn kp law fac loc cl r g.1 ne size
  have hn : 0 ≤ hits Y (cut n Y q a) I := measureReal_nonneg
  rw [abs_of_nonneg hn]
  refine (le_mul_of_one_le_left hn (one_le_pow₀ (Real.one_le_exp (by norm_num)))).trans (h.trans ?_)
  rw [cover,cover,fittedBase,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg base_nn _)
  have bp := block_price_nn (m:=0) (T:=T) kp
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith : 1 ≤ 1+blockPrice 0 T κ) ne.card_pos.ne')


theorem pop_major (law : Laws P M κ K b ρ) (fac : Factor P F)
    (qs : q ≤ cut n (rowsOf F) q a) (I : Finset (Fin p)) :
    |diagonal n (rowsOf F) q a I| ≤ cover (table F q) 1 I := by
  rw [diagonal,population_hits law.std fac,cover,one_pow,one_mul,
    abs_of_nonneg (joint_nn (table_nn _ _) _),joint_eq,joint_eq]
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  exact measureReal_mono fun x hx j hj => qs.trans_lt (hx j hj)

end SparseRank
end Counts
end HD44.Six
