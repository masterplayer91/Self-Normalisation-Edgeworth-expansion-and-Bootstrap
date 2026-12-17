import HD44.PopRetTail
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
open Wild45 (setAt)
variable {X : Rows m p} {R₀ : ℝ} {r₀ : Fin p → ℝ}


theorem scalar_tilt {x y a s : ℝ} (ap : 0 < a) (xn : 0 ≤ x) (un : 0 ≤ u)
    (cap : u*a*exp (s+u*x) ≤ 1) (sy : exp (2*s) ≤ y) :
    exp s*exp (u*x) ≤ exp s + u*a*(y+2) + (2*u/a^2)*x^3 := by
  have exp2 : exp (u*x) ≤ 1+u*x+(u*x)^2*exp (u*x) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (-(u*x))) (exp_nonneg (u*x))
    rw [←exp_add,add_neg_cancel,exp_zero] at h
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ 1+u*x by positivity)]
  have e := mul_le_mul_of_nonneg_left exp2 (exp_nonneg s)
  have c := mul_le_mul_of_nonneg_right cap (show 0 ≤ a*u*x^2 by positivity)
  rw [exp_add] at c
  rw [two_mul,exp_add] at sy
  have v : a*x^2 ≤ a^3+x^3 := by
    rcases le_total x a with l|l
    · linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xn l 2) ap.le,
        show 0 ≤ x^3 by positivity]
    · linarith only [mul_le_mul_of_nonneg_right l (sq_nonneg x),show 0 ≤ a^3 by positivity]
  rw [div_mul_eq_mul_div,add_div_eq_mul_add_div _ _ (by positivity),
    le_div_iff₀ (by positivity)]
  linarith only [c,mul_le_mul_of_nonneg_right e (sq_nonneg a),
    mul_le_mul_of_nonneg_right sy (show 0 ≤ u*a^3 by positivity),
    mul_le_mul_of_nonneg_right (sq_nonneg (a*exp s-x)) (show 0 ≤ u*a by positivity),
    mul_le_mul_of_nonneg_right v un,mul_nonneg (show 0 ≤ a^2*u*x by positivity) (exp_nonneg s)]

theorem score_lower (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (size : (I.card:ℝ) ≤ Dsize n p)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) (es : L*eps n p ≤ 1/64)
    (eu : eps n p ≤ 1) :
    1/4 ≤ Z (P:Measure (Vec p)) (score n θ) ∧
    (∫ x,exp (2*score n θ x) ∂(P:Measure (Vec p))) ≤ exp 2+L := by
  let Q := (P:Measure (Vec p))
  have i : Integrable (fun x => score n θ x ^ 2) Q := by
    apply int_bdd _ ((score_meas n θ).pow_const _) (V:=(logInv n p)^2)
    intro x
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
  have ie := score_exp_int P bd
  have ep : 0 < eps n p := eps_pos
  have v := score_moment std mom ht tp ln size bd
  have m : (∫ x,(score n θ x)^2 ∂Q) ≤ 1/64 := by
    exact v.trans ((mul_le_mul_of_nonneg_left
      (show eps n p^2 ≤ eps n p by nlinarith) ln).trans es)
  have h (x : Vec p) : 1/2-score n θ x^2 ≤ exp (score n θ x) := by
    linarith only [add_one_le_exp (score n θ x),sq_nonneg (score n θ x+1/2)]
  constructor
  · have g := integral_mono ((integrable_const _).sub i) ie h
    simp only [Pi.sub_apply] at g
    rw [integral_sub (integrable_const _) i,integral_const,measureReal_univ_eq_one,one_smul] at g
    unfold Z
    linarith only [m,g]
  have e (x) : exp (2*score n θ x) ≤ exp 2+score n θ x^2/eps n p^2 := by
    rcases le_total (score n θ x) 1 with l|l
    · exact (exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (by positivity))
    have r := exp_le_exp.mpr ((le_abs_self _).trans (bd x))
    rw [logInv,exp_neg,exp_log ep] at r
    rw [two_mul,exp_add,←sq]
    exact (pow_le_pow_left₀ (exp_nonneg _) r 2).trans ((show (eps n p)⁻¹^2 ≤
      score n θ x^2/eps n p^2 by rw [inv_pow,←one_div]
                                 exact div_le_div_of_nonneg_right (one_le_pow₀ l) (by positivity)).trans
      (le_add_of_nonneg_left (exp_nonneg _)))
  apply (integral_mono_of_nonneg (ae_of_all _ (fun _ => exp_nonneg _))
    ((integrable_const _).add (i.div_const _)) (ae_of_all _ e)).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) (i.div_const _),integral_div,integral_const,
    measureReal_univ_eq_one,one_smul]
  exact add_le_add le_rfl ((div_le_iff₀ (by positivity)).mpr v)

end Osc.Retain
end HD44.Six
