import HD44.XHHigh
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable {G : ι → Ω → ℂ} {z : ι → ℂ}

theorem norm_prod (hf : Bdd f) (hg : Bdd g) :
    Integrable (fun x => ‖f x‖ * ‖g x‖) μ := by
  simpa only [norm_mul] using ((hf.mul hg).int μ).norm

theorem norm_pow_int (hf : Bdd f) (m : ℕ) :
    Integrable (fun x => ‖f x‖ ^ m) μ := by
  simpa only [norm_pow] using ((bdd_pow hf m).int μ).norm

theorem first_le (hf : Bdd f) (hg : ∀ i,Bdd (G i))
    (hc : (∫ x,mark G z x ∂μ) = 0) (hd : ∀ x, ‖f x‖ ≤ H) :
    ‖first μ (fun x => Complex.exp (f x)) G z‖ ≤
      exp H * ∫ x, ‖f x‖ * ‖mark G z x‖ ∂μ := by
  have hm := mark_bdd hg z
  have fl := (hf.ex.mul hm).int μ
  rw [first,←sub_zero (∫ x,Complex.exp (f x) * mark G z x ∂μ),←hc,←integral_sub fl (hm.int μ)]
  rw [←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (fl.sub (hm.int μ)).norm ((norm_prod hf hm).const_mul _) ?_)
  intro x
  dsimp only
  rw [show Complex.exp (f x)*mark G z x-mark G z x = (Complex.exp (f x)-1)*mark G z x by ring,
    norm_mul,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have h := Uniform.Cubic.Weighted.rem1 (f x)
  rw [pow_one] at h
  rw [mul_comm (exp H)]
  exact h.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hd x)) (norm_nonneg _))

theorem second_le (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i,Bdd (G i))
    (z : ι → ℂ) (hd : ∀ x, ‖f x‖ ≤ H) :
    ‖second μ (fun x => Complex.exp (f x)) G z‖ ≤
      exp H * ∫ x, ‖mark G z x‖^2 ∂μ := by
  have hm := mark_bdd hg z
  have fl := (hf.ex.mul (bdd_pow hm 2)).int μ
  rw [second,norm_div,Complex.norm_ofNat,←integral_const_mul]
  refine (div_le_self (norm_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ?_
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono fl.norm ((norm_pow_int hm 2).const_mul _) ?_)
  intro x
  dsimp only
  rw [norm_mul,norm_pow,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((Complex.re_le_norm _).trans (hd x)))
    (sq_nonneg _)

theorem tail_le (μ : Measure Ω) [IsFiniteMeasure μ] (hf : Bdd f) (hg : ∀ i,Bdd (G i))
    (z : ι → ℂ) (hd : ∀ x, ‖f x‖ ≤ H) (hs : ∀ x, ‖mark G z x‖ ≤ U) :
    ‖factor μ (fun x => Complex.exp (f x)) G z - quad μ (fun x => Complex.exp (f x)) G z‖ ≤
      exp (H+U) * ∫ x, ‖mark G z x‖^3 ∂μ := by
  have hm := mark_bdd hg z
  have e := hf.ex
  have fl := (e.mul hm.ex).int μ
  have i₁ := e.int μ
  have i₂ := (e.mul hm).int μ
  have i₃ := ((e.mul (bdd_pow hm 2)).int μ).div_const 2
  have i₄ : Integrable (fun x => Complex.exp (f x) + Complex.exp (f x) * mark G z x) μ := i₁.add i₂
  have i₅ : Integrable (fun x => Complex.exp (f x) + Complex.exp (f x) * mark G z x +
      Complex.exp (f x)*mark G z x^2/2) μ := i₄.add i₃
  rw [factor,quad,first,second,←integral_div,←integral_add i₁ i₂,
    ←integral_add i₄ i₃,←integral_sub fl i₅,←integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (fl.sub i₅).norm ((norm_pow_int hm 3).const_mul _) ?_)
  intro x
  dsimp only
  let a := Complex.exp (f x)
  let b := mark G z x
  rw [show a * Complex.exp b - (a + a * b + a * b ^ 2 / 2) =
       a * (Complex.exp b - (1 + b + b^2/2)) by ring,norm_mul]
  have ca : ‖a‖ ≤ exp H := by
    rw [show a = Complex.exp (f x) from rfl,Complex.norm_exp]
    exact exp_le_exp.mpr ((Complex.re_le_norm _).trans (hd x))
  rw [exp_add,mul_assoc]
  refine mul_le_mul ca ((Uniform.Cubic.Weighted.taylor2 b).trans ?_) (norm_nonneg _) (exp_pos _).le
  rw [mul_comm (exp U)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hs x)) (by positivity)

end High
end HD44.Six.Counts.SparseRank.Pop
