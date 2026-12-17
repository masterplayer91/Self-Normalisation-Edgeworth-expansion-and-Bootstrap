import HD44.Mills
import HD44.Chernoff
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

theorem third_exp (h : |u| ≤ B) :
    exp u ≤ 1 + u + u^2/2 + (1+exp B)* |u|^3 := by
  rcases le_total |u| 1 with e|e
  · have r := (abs_le.mp (exp_bound e (n:=3) (by decide))).2
    norm_num [sum_range_succ,Nat.factorial] at r
    linarith only [r,show 0 ≤ |u|^3 by positivity,show 0 ≤ exp B* |u|^3 by positivity]
  have q := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) e) (exp_nonneg B)
  linarith only [exp_le_exp.mpr ((le_abs_self u).trans h),q,sq_nonneg (u+1),
    show 0 ≤ |u|^3 by positivity,zero_le_one (α:=ℝ)]

theorem down_exp (h : u ≤ 0) : exp u ≤ 1+u+u^2 := by
  rcases le_total (-1) u with e|e
  · exact exp_small (abs_le.mpr ⟨e,h.trans zero_le_one⟩)
  nlinarith [exp_le_one_iff.mpr h]

theorem mgf_linear (μ : Measure E) [IsProbabilityMeasure μ] (m : BD f)
    (h : ∀ z, |f z| ≤ B) (b : ∀ z, |f z|^3 ≤ c) :
    Z μ f ≤ exp ((∫ z,f z ∂μ) + (∫ z,f z ^2 ∂μ)/2 + (1+exp B)*c) := by
  have g (z) : exp (f z) ≤ 1+f z + (f z)^2/2 + (1+exp B)*c := by
    exact (third_exp (h z)).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (b z) (by positivity)))
  have i : Integrable (fun z => 1+f z) μ := (integrable_const (1:ℝ)).add (m.int _)
  have j : Integrable (fun z => 1+f z+(f z)^2/2) μ := i.add ((m.sq.int _).div_const _)
  apply le_trans (integral_mono (m.ex.int _) (j.add (integrable_const _)) g)
  simp only [Pi.add_apply,integral_add j (integrable_const _),integral_add i ((m.sq.int μ).div_const 2),
    integral_add (integrable_const _) (m.int μ),integral_div,integral_const,
    measureReal_univ_eq_one,one_smul]
  exact le_trans (by linarith) (add_one_le_exp _)

theorem mgf_down (μ : Measure E) [IsProbabilityMeasure μ] (m : BD f)
    (h : ∀ z, f z ≤ 0) :
    Z μ f ≤ exp ((∫ z,f z ∂μ) + (∫ z,f z ^2 ∂μ)) := by
  have i : Integrable (fun z => 1+f z) μ := (integrable_const (1:ℝ)).add (m.int _)
  apply le_trans (integral_mono (m.ex.int _) (i.add (m.sq.int _)) (fun z => down_exp (h z)))
  simp only [Pi.add_apply,integral_add i (m.sq.int μ),integral_add (integrable_const _) (m.int μ),
    integral_const,measureReal_univ_eq_one,one_smul]
  exact le_trans (by linarith) (add_one_le_exp _)

theorem second_shift (μ : Measure E) [IsProbabilityMeasure μ] (m : BD f)
    (h : (∫ z,f z ∂μ) = 0) (d : ℝ) :
    (∫ z,f z ^2 ∂μ) ≤ ∫ z,(f z-d)^2 ∂μ := by
  have e (z) : (f z-d)^2 = f z^2 - (2*d)*f z + d^2 := by ring
  simp_rw [e]
  have i : Integrable (fun z => f z^2-2*d*f z) μ :=
    (m.sq.int _).sub ((m.int _).const_mul _)
  rw [integral_add i (integrable_const _),integral_sub (m.sq.int _) ((m.int _).const_mul _),
    integral_const_mul,h,mul_zero,sub_zero]
  exact le_add_of_nonneg_right (integral_nonneg (fun _ => sq_nonneg _))

def tailCost (B C : ℝ) := (2*exp (2*B)+1)*exp (C+4*B)
theorem tails (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (hb : ∀ j x, |Y j x| ≤ B) (sp : 0 < s)
    (lo : ∀ d : Fin n → ℝ, s^2/2 ≤ ∑ i,∫ z,(Y i z-d i)^2 ∂(Q i:Measure E))
    (hi : (∑ i,∫ z,Y i z^2 ∂(Q i:Measure E)) ≤ 2*s^2)
    (mg : Z (indRows Q) (total Y) ≤ exp (s^2/2 + C)) (u : ℝ) :
    (indRows Q).real (tail Y (s^2-u)) ≤ tailCost B C * (exp (-(s^2)/2)/s) * exp u := by
  apply le_of_mul_le_mul_left _ sp
  refine (sharp Q m hb sp lo hi mg (s^2-u)).trans_eq ?_
  unfold tailCost
  rw [show s^2/2+C-(s^2-u)+4*B = C+4*B+(-(s^2)/2)+u by ring,exp_add _ u,
    exp_add (C+4*B)]
  field_simp;ring
end Mill

end HD44.Six
