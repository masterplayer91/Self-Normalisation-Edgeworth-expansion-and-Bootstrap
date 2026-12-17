import HD44.UTiltMom
import HD44.UTiltPoint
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


open Counts.SparseRank (order)
open Uniform.Cubic (cutoff_log log_dim_room small_order scale_sq)


theorem tilt_one_row (law : Laws P M κ K b ρ) (ht : On θ I) (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    (∫ x,exp (2*score n θ x) ∂(P : Measure (Vec p))) ≤
        exp (tiltPrice M K L * I.card * Dsize n p / n) ∧
      exp (-(tiltPrice M K L * I.card * Dsize n p / n)) ≤
        Z (P:Measure (Vec p)) (score n θ) := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have pw := tilt_pointwise ht hi tp ln rs
  obtain ⟨ib,r⟩ := raw_score_first law n θ
  obtain ⟨iv,v⟩ := raw_score_second law tp
  obtain ⟨iw,w⟩ := tilt_load_bound law.mom I
  let d := tiltCharge L*(Dsize n p/n)
  let c := tiltPrice M K L * I.card * Dsize n p / n
  have dn : 0 ≤ d := by unfold d tiltCharge;positivity
  have w' := mul_le_mul_of_nonneg_left w dn
  have cs : c = 8 * (|K| * |L| * (I.card*Dsize n p) / n) + d * (I.card * (1+|M|)) := by
    unfold c tiltPrice d
    ring
  constructor
  · have h : (∫ x,exp (2*score n θ x) ∂(P:Measure (Vec p))) ≤
        ∫ x, 1+2*rawScore n θ x+8*rawScore n θ x^2+d*tiltLoad I x ∂(P:Measure (Vec p)) :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => exp_nonneg _)
        ((((integrable_const _).add (ib.const_mul 2)).add (iv.const_mul 8)).add (iw.const_mul d))
        (ae_of_all _ fun x => (pw x).1)
    have is₁ : Integrable (fun x => 1+2*rawScore n θ x) (P:Measure (Vec p)) :=
      (integrable_const _).add (ib.const_mul 2)
    have is₂ : Integrable (fun x => 1+2*rawScore n θ x+8*rawScore n θ x^2) (P:Measure (Vec p)) :=
      is₁.add (iv.const_mul 8)
    rw [integral_add is₂ (iw.const_mul d),integral_add is₁ (iv.const_mul 8),
      integral_add (integrable_const _) (ib.const_mul 2),integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul,integral_const_mul,
      integral_const_mul,r] at h
    refine h.trans (le_trans ?_ (add_one_le_exp c))
    linarith only [cs,w',v]
  · have bd : ∀ x, |score n θ x| ≤ logInv n p := by
      intro x
      linarith only [(tilt_small ht hi tp ln rs).2.2.2 x,abs_nonneg (score n θ x)]
    have k (x : Vec p) :
        exp (-c) * ((rawScore n θ x - d * tiltLoad I x) + (c+1)) ≤ exp (score n θ x) := by
      have e : rawScore n θ x - d * tiltLoad I x ≤ score n θ x := (pw x).2
      rw [show score n θ x = -c + (score n θ x + c) by ring,exp_add]
      exact mul_le_mul_of_nonneg_left
        ((show rawScore n θ x - d * tiltLoad I x + (c + 1) ≤ score n θ x + c + 1 by
          linarith only [e]).trans (add_one_le_exp _)) (exp_nonneg _)
    have h : (∫ x, exp (-c) * ((rawScore n θ x - d * tiltLoad I x) + (c+1))
        ∂(P:Measure (Vec p))) ≤ Z (P:Measure (Vec p)) (score n θ) :=
      integral_mono (((ib.sub (iw.const_mul d)).add (integrable_const _)).const_mul _)
        (score_exp_int P bd) k
    have it : Integrable (fun x => rawScore n θ x - d * tiltLoad I x) (P:Measure (Vec p)) :=
      ib.sub (iw.const_mul d)
    rw [integral_const_mul,integral_add it (integrable_const _),
      integral_sub ib (iw.const_mul d),integral_const_mul,r,integral_const,measureReal_univ_eq_one,
      one_smul] at h
    refine le_trans ?_ h
    refine le_mul_of_one_le_right (exp_nonneg _) ?_
    linarith only [cs,w',show 0 ≤ |K| * |L| * (I.card*Dsize n p) / n by positivity]

theorem tilt_double_int (P : RowLaw p) (ht : On θ I) (hi : I.card ≤ order n p)
    (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit L) :
    Integrable (fun x => exp (2*score n θ x)) (P:Measure (Vec p)) := by
  refine int_bdd _ ((measurable_const.mul (score_meas n θ)).exp) (V:=exp (logInv n p))
    (fun x => ?_)
  rw [abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr ((mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num)).trans
    ((tilt_small ht hi tp ln rs).2.2.2 x))

end Osc.Retain
end HD44.Six
