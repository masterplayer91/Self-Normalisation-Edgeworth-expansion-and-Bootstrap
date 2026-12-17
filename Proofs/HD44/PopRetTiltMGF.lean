import HD44.PopRetMGF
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


def mgfBill (n p : ℕ) (u L B : ℝ) := 4*u*mu n p^2*(exp 2 + L + 2 + 2*B)

theorem row_mgf {j : Fin p} {r : Fin (F j).count}
    (sc : (F j).Scale n P j B) (ln : 0 ≤ L)
    (bd : ∀ x, |score n θ x| ≤ logInv n p)
    (lo : 1/4 ≤ Z (P:Measure (Vec p)) (score n θ))
    (hi : (∫ x,exp (2*score n θ x) ∂(P:Measure (Vec p))) ≤ exp 2+L)
    (un : 0 ≤ u)
    (cap : ∀ x,u * mu n p^2 * exp (score n θ x + u*|(F j).row n r x|) ≤ 1) :
    BD (absCharge n F u j r) ∧
    Z ((P:Measure (Vec p)).tilted (score n θ)) (absCharge n F u j r) ≤
      exp (mgfBill n p u L B) := by
  let Q := (P:Measure (Vec p))
  let a := mu n p ^ 2
  have ap : 0 < a := pow_pos mu_pos _
  have bp := zero_lt_one.trans_le sc.one
  have b : BD (absCharge n F u j r) := by
    refine ⟨measurable_const.mul (((F j).row_m n r).abs),u*B,by positivity,?_⟩
    intro x
    rw [absCharge,abs_mul,abs_of_nonneg un,abs_abs]
    exact mul_le_mul_of_nonneg_left (Cubic.cap sc r x) un
  have e2 : Integrable (fun x => exp (2*score n θ x)) Q := by
    refine int_bdd _ (measurable_const.mul (score_meas n θ)).exp
      (V:=exp (2*logInv n p)) ?_
    intro x
    rw [abs_of_pos (exp_pos _),exp_le_exp]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bd x)) (by norm_num)
  have e1 := score_exp_int P bd
  have e3 := (Cubic.bounded3 sc r).int Q
  have p1 := (e2.add (integrable_const 2)).const_mul (u*a)
  have p2 := e3.const_mul (2*u/a^2)
  have cmp := integral_mono_of_nonneg
    (ae_of_all _ (fun x => mul_nonneg (exp_nonneg _) (exp_nonneg _)))
    ((e1.add p1).add p2)
    (ae_of_all _ (fun x => scalar_tilt ap (abs_nonneg _) un (cap x) le_rfl))
  rw [integral_add' (e1.add p1) p2,integral_add' e1 p1,integral_const_mul,integral_const_mul,
    integral_add' e2 (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at cmp
  have q := mul_le_mul_of_nonneg_left (sc.moment r) (show 0 ≤ 2*u/a^2 by positivity)
  rw [show 2*u/a^2 * (B*(mu n p^2)^3) = 2*u*a*B by
    change 2*u/a^2*(B*a^3) = _
    field_simp;ring] at q
  refine ⟨b,?_⟩
  unfold Z at *
  rw [integral_tilted]
  simp only [smul_eq_mul,div_mul_eq_mul_div,integral_div]
  refine (div_le_iff₀ (lt_of_lt_of_le (by norm_num) lo)).mpr ?_
  have mn : 0 ≤ mgfBill n p u L B := by unfold mgfBill;positivity
  have pay := mul_le_mul_of_nonneg_right mn (sub_nonneg.mpr lo)
  have ex := mul_le_mul_of_nonneg_right (add_one_le_exp (mgfBill n p u L B))
    (le_trans (by norm_num) lo)
  have e := mul_le_mul_of_nonneg_left hi (show 0 ≤ u*a by positivity)
  unfold absCharge mgfBill
  unfold mgfBill at ex pay
  unfold a Q at *
  linarith! only [ex,pay,cmp,q,e]

end Osc.Retain
end HD44.Six
