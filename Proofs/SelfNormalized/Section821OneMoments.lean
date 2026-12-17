import SelfNormalized.Section821OneRankScore

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}


theorem weighted_noise (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p) (w:Vec n):
    f (gramNoise id x w)=∑i,(f (outer (x i))/n)*(w i^2-1):=by
  rw [noise_response,sum_div]
  exact sum_congr rfl fun _ _=>by ring

theorem bounded_square (wt:weightClass ν B):
    ∀ᵐ y ∂(ν : Measure ℝ), |y ^ 2 - 1| ≤ B ^ 2 + 1 :=
  wt.2.2.mono fun y hy=>by
    have d:=pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at d
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]

/-- Exact conditional mean and variance of a fixed Gram response.
The linear functional may depend on the original observations. -/
theorem response_moments (wt:weightClass ν B) (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p):
    Integrable (fun w=>f (gramNoise id x w)) (sample ν n) ∧
    (∫w,f (gramNoise id x w) ∂sample ν n)=0 ∧
    Integrable (fun w=>f (gramNoise id x w)^2) (sample ν n) ∧
    (∫w,f (gramNoise id x w)^2 ∂sample ν n)=
      (∑i,(f (outer (x i))/n)^2)*((∫y,y^4 ∂(ν:Measure ℝ))-1):=by
  have hmean : ∫ y, (y ^ 2 - 1) ∂(ν : Measure ℝ) = 0 := by
    rw [integral_sub (weight_pow_integrable wt 2) (integrable_const 1), wt.2.1]; simp
  let a:=fun i=>f (outer (x i))/n
  have I (i:Fin n):Integrable (fun w:Vec n=>a i*(w i^2-1)) (sample ν n):=
    (coord_bdd_integrable (f:=fun w:Vec n=>w i^2-1) (by fun_prop)
      (coord_ae (bounded_square wt) i)).const_mul _
  simp_rw [weighted_noise]
  refine ⟨integrable_finset_sum _ (fun i _=>I i),?_,?_,?_⟩
  · change (∫w:Vec n,∑i,a i*(w i^2-1) ∂sample ν n)=0
    rw [integral_finset_sum _ (fun i _=>I i)]
    apply sum_eq_zero
    intro i _
    rw [integral_const_mul]
    have d:=Section813.pi_single (fun _:Fin n=>(ν:Measure ℝ)) i (fun y=>y^2-1)
    unfold sample
    rw [d,hmean,mul_zero]
  · apply coord_bdd_integrable (C:=(∑i,|a i| *(B^2+1))^2) (by fun_prop)
    have bw:∀ᵐ w ∂sample ν n,∀i,|w i^2-1|≤B^2+1:=ae_all_iff.mpr fun i=>coord_ae (bounded_square wt) i
    filter_upwards [bw] with w h
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)) 2
    intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  · rw [weighted_sum_sq (fun y=>y^2-1) (by fun_prop) (bounded_square wt) hmean,
      lift_sq_moment wt]

#print axioms response_moments

/-- The covariance with a bootstrap linear form recovers the empirical
third tensor contraction exactly under the third moment match. -/
theorem response_covariance (wt:weightClass ν B) (match3:Matches ν)
    (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p) (a:Vec n):
    (∫w,f (gramNoise id x w)*(∑i,a i*w i) ∂sample ν n)=
      (∑i,f (outer (x i))*a i)/(n:ℝ):=by
  let b:=fun i=>f (outer (x i))/n
  have e (w:Vec n):f (gramNoise id x w)*(∑i,a i*w i)=
      ∑i,∑j,(b i*a j)*((w i^2-1)*w j):=by
    rw [weighted_noise,Finset.sum_mul_sum]
    exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by unfold b;ring
  have hi(i j:Fin n):Integrable (fun w:Vec n=>(b i*a j)*((w i^2-1)*w j)) (sample ν n):=by
    refine Integrable.const_mul ?_ _
    apply coord_bdd_integrable (C:=(B^2+1)*B) (by fun_prop)
    filter_upwards [coord_ae (bounded_square wt) i,coord_ae wt.2.2 j] with w g h
    rw [abs_mul];exact mul_le_mul g h (abs_nonneg _) (by positivity)
  have u:(∫y,(y^2-1)*y ∂(ν:Measure ℝ))=1:=by
    have i:Integrable (fun y:ℝ=>y) (ν:Measure ℝ):=by simpa using weight_pow_integrable wt 1
    simp_rw [show ∀y:ℝ,(y^2-1)*y=y^3-y by intros;ring]
    unfold Matches at match3
    rw [integral_sub (weight_pow_integrable wt 3) i,match3,wt.1,sub_zero]
  have r(i j:Fin n):(∫w:Vec n,(w i^2-1)*w j ∂sample ν n)=if j=i then 1 else 0:=by
    by_cases d:j=i
    · subst j
      have z:=Section813.pi_single (fun _:Fin n=>(ν:Measure ℝ)) i (fun y=>(y^2-1)*y)
      unfold sample;rw [z,u,if_pos rfl]
    have z:=Section813.pi_pair (fun _:Fin n=>(ν:Measure ℝ)) (Ne.symm d)
      (fun y=>y^2-1) (fun y=>y)
    unfold sample;rw [z,wt.1,mul_zero,if_neg d]
  simp_rw [e]
  rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>hi i j)),sum_div]
  refine sum_congr rfl fun i _=>?_
  rw [integral_finset_sum _ (fun j _=>hi i j)]
  simp_rw [integral_const_mul,r]
  simp [b,mul_ite]
  ring

#print axioms response_covariance
end OrdinaryWildThreeHalves.EvenFit.One
