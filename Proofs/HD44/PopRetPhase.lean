import HD44.PopRetSetup
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Uniform.Cubic (cutoff_log log_dim_room small_order)
open Counts.SparseRank (order)
def goodLaw (P : RowLaw p) (n : ℕ) (F : Fin p → Cubic p)
    (I : Finset (Fin p)) (J : ℝ) (θ : Vec p) :=
  ProbabilityTheory.cond ((P:Measure (Vec p)).tilted (score n θ)) (retained n F I J)

/-- One event and one conditioned law are fixed before the frequency direction,
the signs and the frozen chart point are chosen. -/
def Successful (P : RowLaw p) (n : ℕ) (F : Fin p → Cubic p) (I : Finset (Fin p)) (J : ℝ)
    (θ : Vec p) (B H b ρ : ℝ) : Prop :=
  let Q := (P:Measure (Vec p)).tilted (score n θ)
  let E := retained n F I J
  IsProbabilityMeasure Q ∧ Q.real Eᶜ ≤ 1/8 ∧ Q E ≠ 0 ∧
  IsProbabilityMeasure (goodLaw P n F I J θ) ∧
  ∀ (V : ∀ j,Fin (F j).count → ℝ), (∀ j i, |V j i| ≤ B) →
  ∀ s z : Vec p, (∀ j, |s j| = 1) → On z I → ∑ j,z j^2 = 1 →
  ∀ t : ℝ, 1 ≤ |t| → |t| * (√(Dsize n p))^9 ≤ H*(n:ℝ)^2 →
  ‖phi (goodLaw P n F I J θ) (rowPhase n F V s z t)‖ ≤
    exp (-(lossRate b ρ 1/8 * min 1 (t^2/n)))

theorem phase_success (law : Laws P M κ K b ρ) (norm : ∀ j,(F j).Normalized n P A)
    (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (ln : 0 ≤ L) (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (eq : J = retainPrice (Cubic.normCost A M) b ρ)
    (rs : goalRate n p < cutoffRate M A B H b ρ L J) :
    Successful P n F I J θ B H b ρ := by
  have jp : 0 < J := eq.symm ▸ retainPrice_pos bp ru _
  obtain ⟨dx,lg,kc,size,es,eu,cut⟩ := score_small ln jp io rs
  have bd := score_bound ht tp ln dx lg kc
  have ie := score_exp_int P bd
  haveI := isProbabilityMeasure_tilted ie
  have sc (j) := (F j).scale_of_normalized mn law.mom (norm j) j
  have rv := rare_gate law.std law.mom sc ine jp
  rw [show (1+Cubic.normCost A M^2)/J = _ by rw [eq,price_eq]] at rv
  obtain ⟨base,small⟩ := le_min_iff.mp rv
  have rare := tilted_rare law.std law.mom ht tp ln size bd es eu small
  have me := retained_meas n F I J
  have ok : ((P:Measure (Vec p)).tilted (score n θ)) (retained n F I J) ≠ 0 := by
    rw [measureReal_compl me,measureReal_univ_eq_one] at rare
    intro h
    rw [Measure.real,h,ENNReal.toReal_zero] at rare
    linarith
  refine ⟨inferInstance,rare,ok,cond_isProbabilityMeasure ok,?_⟩
  intro V vb s z ss hz un t lo hi
  rw [exact_phase]
  unfold cutoffRate at rs
  exact (retained_gap law mn (by unfold coeffCost;positivity) hn bp ru (lt_min_iff.mp rs).1
    (total_mass norm vb ss hz un size) (energy norm vb ss un) lo hi me base ie
    (score_meas n θ) (score_gate ht tp ln size jp cut) zero_le_one).2

/-- Uniform retained one-row contraction for the actual empirical cubic tensors,
including repeated coordinate labels and arbitrary signs. -/
theorem empirical_retained (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (ln : 0 ≤ L) (ap : 1+4*M ≤ A) (B : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ n p : ℕ, ∀ [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ Y : Correction.Faces n p, Cubic.Empirical P A Y →
      ∃ F : Fin p → Cubic p, (∀ j, (F j).Normalized n P (3*A) ∧ Y j = (F j).face) ∧
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ θ : Vec p, On θ I → (∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) →
      Successful P n F I J θ B H b ρ := by
  let J := retainPrice (Cubic.normCost (3*A) M) b ρ
  refine ⟨J,retainPrice_pos bp ru _,min 1 (cutoffRate M (3*A) B H b ρ L J),
    lt_min zero_lt_one (cutoffRate_pos mn hn bp ru _ _ _ _),?_⟩
  intro n p hn' hp rate P law Y emp
  obtain ⟨r1,r2⟩ := lt_min_iff.mp rate
  choose F hf using Cubic.polynomial_of_empirical mn law.mom r1.le ap emp
  exact ⟨F,hf,fun _ ine io _ ht tp =>
    phase_success law (fun j => (hf j).1) mn hn bp ru ln ine io ht tp rfl r2⟩

end Osc.Retain
end HD44.Six
