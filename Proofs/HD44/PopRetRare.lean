import HD44.PopRetScore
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

theorem score_moment (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (size : (I.card:ℝ) ≤ Dsize n p)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) :
    (∫ x,(score n θ x)^2 ∂(P:Measure (Vec p))) ≤ L*eps n p^2 := by
  have h (j : Fin p) (_ : j ∈ I) : Integrable (fun x => x j^2) (P:Measure (Vec p)) := by
    simpa [sq] using pair_int mom j j
  have i : Integrable (fun x => score n θ x ^ 2) (P:Measure (Vec p)) := by
    apply int_bdd _ ((score_meas n θ).pow_const _) (V:=(logInv n p)^2)
    intro x
    simpa [abs_pow] using pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
  refine (integral_mono i ((integrable_finset_sum I h).const_mul _)
    (project_score ht tp ln)).trans ?_
  have one (j : Fin p) : (∫ x, x j^2 ∂(P:Measure (Vec p))) = 1 := by
    simpa [sq,correl] using (std j).2
  rw [integral_const_mul,integral_finset_sum _ h]
  simp only [one,sum_const,nsmul_eq_mul,mul_one]
  exact unit_cost ln size

theorem score_exp_int (P : RowLaw p) (bd : ∀ x,|score n θ x| ≤ logInv n p) :
    Integrable (fun x => exp (score n θ x)) (P:Measure (Vec p)) :=
  int_bdd _ (score_meas n θ).exp (V:=exp (logInv n p)) (fun x => by
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (bd x)))

theorem tilted_rare (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)
    (ht : On θ I) (tp : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (size : (I.card:ℝ) ≤ Dsize n p)
    (bd : ∀ x,|score n θ x| ≤ logInv n p) (es : L*eps n p ≤ 1/64)
    (eu : eps n p ≤ 1)
    (bad : (P:Measure (Vec p)).real Eᶜ ≤ 1/(64*exp 1)) :
    ((P:Measure (Vec p)).tilted (score n θ)).real Eᶜ ≤ 1/8 := by
  let Q := (P:Measure (Vec p))
  let z := ∫ x,exp (score n θ x) ∂Q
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
  have lo : 1/4 ≤ z := by
    have g := integral_mono ((integrable_const _).sub i) ie h
    simp only [Pi.sub_apply] at g
    rw [integral_sub (integrable_const _) i,integral_const,measureReal_univ_eq_one,one_smul] at g
    unfold z
    linarith only [m,g]
  have bound (x : Vec p) : exp (score n θ x) ≤ exp 1 + (score n θ x)^2 / eps n p := by
    rcases le_total (score n θ x) 1 with l|l
    · exact (exp_le_exp.mpr l).trans (le_add_of_nonneg_right (by positivity))
    have r := exp_le_exp.mpr ((le_abs_self _).trans (bd x))
    rw [logInv,exp_neg,exp_log ep,←one_div] at r
    exact (r.trans (div_le_div_of_nonneg_right (one_le_pow₀ l) ep.le)).trans
      (le_add_of_nonneg_left (exp_pos _).le)
  have max : (∫ x in Eᶜ,exp (score n θ x) ∂Q) ≤ 1/32 := by
    have a := integral_mono ie.integrableOn
      ((integrable_const _).add (i.integrableOn.div_const _)) bound (μ:=Q.restrict Eᶜ)
    simp only [Pi.add_apply] at a
    rw [integral_add (integrable_const _) (i.integrableOn.div_const _),
      setIntegral_const,smul_eq_mul,integral_div] at a
    have c := setIntegral_le_integral (s:=Eᶜ) i (ae_of_all _ fun x => sq_nonneg _)
    have d : (∫ x in Eᶜ,(score n θ x)^2 ∂Q)/eps n p ≤ 1/64 :=
      (div_le_iff₀ ep).mpr ((c.trans v).trans (by
        linarith only [mul_le_mul_of_nonneg_right es ep.le]))
    have b := (le_div_iff₀ (by positivity : 0 < 64*exp 1)).mp bad
    unfold Q at *
    linarith only [a,b,d]
  rw [Measure.real,tilted_apply_eq_ofReal_integral,integral_div]
  change (ENNReal.ofReal ((∫ x in Eᶜ,exp (score n θ x) ∂Q)/z)).toReal ≤ _
  rw [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ => (exp_pos _).le)
    (by linarith))]
  exact (div_le_iff₀ (by linarith : 0 < z)).mpr (by linarith)

end Osc.Retain
end HD44.Six
