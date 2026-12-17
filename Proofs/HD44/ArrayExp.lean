import HD44.Array
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

variable {D σ : ℝ} {X U : Fin n → E → ℝ}
variable (h : ArrayBound Q X U D s C)

def inflate (C : ℝ) := 2*C + (1+exp C)*(4*C)

include h
theorem third_cost (sig : |σ| = 1) (i : Fin n) (z : E) :
    |linear σ X U i z|^3 ≤ X i z^2/D + D*X i z^4 + U i z := by
  have dp := zero_lt_one.trans_le h.Dp
  unfold linear;rcases h.bit i z with e|⟨e,t⟩
  · rw [e,add_zero,abs_mul,sig,one_mul,add_zero]
    apply le_of_mul_le_mul_left _ dp
    rw [mul_add,mul_div_cancel₀ _ dp.ne']
    have q := sq_nonneg (|X i z|-D* |X i z|^2)
    rw [←sq_abs (X i z), ←Even.pow_abs (by decide : Even 4) (X i z)]
    linarith only [q,show 0 ≤ D * |X i z|^3 by positivity]
  simp [t,e]

theorem lin_z (sig : |σ|=1) (i : Fin n) :
    Z (Q i:Measure E) (linear σ X U i) ≤ exp (Erow Q (linear σ X U) i +
      Erow Q (power (linear σ X U) 2) i / 2 + (1+exp C)*(Erow Q (power X 2) i / D +
        D*Erow Q (power X 4) i + Erow Q U i)) := by
  let Y := linear σ X U i
  let μ := (Q i : Measure E)
  have imy : BD Y := bd_linear h σ i
  have w : BD (fun z => (X i z)^4) := by
    simpa only [←pow_mul] using (h.bx i).sq.sq
  have t := (h.bx i).sq.int μ
  have v := w.int μ
  have a : Integrable (fun z => X i z ^2/D+D*X i z^4) μ :=
    (t.div_const _).add (v.const_mul _)
  have b : Integrable (fun z => X i z ^2/D+D*X i z^4 + U i z) μ := a.add ((h.bu i).int _)
  have l : Integrable (fun z => 1+Y z) μ := (integrable_const _).add (imy.int _)
  have m : Integrable (fun z => 1+Y z+Y z^2/2) μ := l.add ((imy.sq.int _).div_const _)
  have e := integral_mono (imy.ex.int μ) (m.add (b.const_mul (1+exp C))) (fun z =>
    (third_exp (cap_linear h sig i z)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (third_cost h sig i z) (by positivity))))
  apply e.trans
  simp only [Pi.add_apply,integral_add m (b.const_mul (1+exp C)),
    integral_add l ((imy.sq.int μ).div_const 2),integral_add (integrable_const _) (imy.int μ),
    integral_const_mul,integral_add a ((h.bu i).int μ),integral_add (t.div_const D) (v.const_mul D),
    integral_div,integral_const,measureReal_univ_eq_one,one_smul]
  apply le_trans _ (add_one_le_exp _)
  unfold Erow power μ Y; linarith

theorem lin_sum (sig : |σ| = 1) :
    Z (indRows Q) (total (linear σ X U)) ≤ exp (s^2/2+inflate C) := by
  refine (prod_mgf Q (fun i => lin_z h sig i)).trans (exp_le_exp.mpr ?_)
  simp only [sum_add_distrib,←mul_sum,←sum_div]
  change (∑ i,Erow Q (linear σ X U) i) + moment Q (linear σ X U) 2 / 2 +
    (1+exp C)*(moment Q X 2/D+D*moment Q X 4+(∑ i,Erow Q U i)) ≤ _
  rw [linear_second h sig]
  have q := (sum_le_sum (s:=univ) (fun i _ => le_abs_self (Erow Q (linear σ X U) i))).trans
    (mean_linear h sig)
  have h₂ := (abs_le.mp h.second).2
  have e : moment Q X 2 /D ≤ 2*C := by
    apply (div_le_iff₀ (zero_lt_one.trans_le h.Dp)).mpr
    nlinarith only [h.big,h.Dp,h.loc,h₂]
  have f : moment Q X 2/D+D*moment Q X 4+(∑ i,Erow Q U i) ≤ 4*C := by
    linarith only [e,h.fourth,small_mean h]
  unfold inflate
  linarith only [q,h₂,small_mean h,
    mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ 1+exp C)]

theorem lower_sum :
    Z (indRows Q) (total (fun i z => -D*X i z^2)) ≤ exp (-D*s^2 + 2*C*D) := by
  have dp := zero_lt_one.trans_le h.Dp
  let c := fun i => -D*Erow Q (power X 2) i + D^2*Erow Q (power X 4) i
  apply le_trans (prod_mgf Q (Y:=fun i z => -D*X i z^2) (c:=c) ?_)
  · unfold c
    rw [sum_add_distrib,←mul_sum,←mul_sum,exp_le_exp]
    change -D*moment Q X 2 + D^2*moment Q X 4 ≤ _
    linarith only [mul_le_mul_of_nonneg_left (abs_le.mp h.second).1 dp.le,
      mul_le_mul_of_nonneg_left h.fourth dp.le]
  intro i
  refine (mgf_down _ ((BD.const (-D)).mul (h.bx i).sq)
    (fun z => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr dp.le) (sq_nonneg _))).trans_eq ?_
  have id (z) : (-D*X i z ^2)^2 = D^2 * X i z^4 := by ring
  simp_rw [id,integral_const_mul];rfl
end Mill

end HD44.Six
