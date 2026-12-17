import SelfNormalized.Section825RunTrial
import SelfNormalized.Section826GramSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

def damping (b ρ : ℝ):ℝ:=(1-ρ)/(2*(b+1)^2)

theorem damping_pos (bp:0<b) (ru:ρ<1):0<damping b ρ:=
  div_pos (sub_pos.mpr ru) (by positivity)

theorem phi_bound {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ] (f:X→ℝ):
    ‖phi μ f‖ ≤ 1:=by
  unfold phi
  simpa only [measureReal_univ_eq_one,mul_one] using
    norm_integral_le_of_norm_le_const (μ:=μ)
      (f:=fun x=>Complex.exp ((f x:ℂ)*Complex.I)) (C:=1)
      (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)

/-- A single lower bound on a subvector of the frequency suffices,
even when the remaining coordinates are arbitrarily large. -/
theorem ray_damping {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    (f:X→ℝ) (fm:Measurable f) (bp:0<b) (ru:ρ<1) (up:0≤u)
    (far:∀j:ℕ,b^2≤(j:ℝ)^2*u → ‖phi μ (fun x=>(j:ℝ)*f x)‖≤ρ):
    ‖phi μ f‖≤exp (-damping b ρ*min 1 u):=by
  rcases eq_or_lt_of_le up with h|h
  · simpa only [←h,min_eq_right zero_le_one,mul_zero,exp_zero] using phi_bound μ f
  let S:=min 1 u
  have sp:0<S:=lt_min one_pos h
  have sr:0<√S:=sqrt_pos.mpr sp
  let j:=⌈b/√S⌉₊
  have jl:b≤(j:ℝ)*√S:=(div_le_iff₀ sr).mp (Nat.le_ceil _)
  have ju:(j:ℝ)*√S≤b+1:=by
    have v:=mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg bp.le sr.le)).le sr.le
    rw [add_mul,div_mul_cancel₀ _ sr.ne',one_mul] at v
    exact v.trans (add_le_add le_rfl (by simpa using sqrt_le_sqrt (show S≤1 from min_le_left ..)))
  have je:((j:ℝ)*√S)^2=(j:ℝ)^2*S:=by rw [mul_pow,sq_sqrt sp.le]
  have big:=pow_le_pow_left₀ bp.le jl 2
  have sm:=pow_le_pow_left₀ (bp.le.trans jl) ju 2
  rw [je] at big sm
  have g:=far j (big.trans (mul_le_mul_of_nonneg_left (min_le_right ..) (sq_nonneg _)))
  have h1:=characteristic_deficit_dilation μ f fm j
  have v0:=phi_bound μ f
  have v1:=mul_nonneg (sq_nonneg (j:ℝ)) (sq_nonneg (1-‖phi μ f‖))
  have v2:=mul_nonneg (norm_nonneg (phi μ (fun x=>(j:ℝ)*f x)))
    (sub_nonneg.mpr (phi_bound μ (fun x=>(j:ℝ)*f x)))
  have lower:1-ρ≤(j:ℝ)^2*(2*(1-‖phi μ f‖)):=by nlinarith only [g,h1,v1,v2]
  have a:=mul_le_mul_of_nonneg_right lower sp.le
  have e:=mul_le_mul_of_nonneg_right sm (sub_nonneg.mpr v0)
  have deficit:damping b ρ*S≤1-‖phi μ f‖:=by
    unfold damping
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [a,e]
  exact le_trans (by linarith only [deficit]:‖phi μ f‖≤-damping b ρ*S+1)
    (add_one_le_exp _)

#print axioms ray_damping
end SelfNormalized.TwoRunBounds.Pop
end
