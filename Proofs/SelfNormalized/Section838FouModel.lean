import SelfNormalized.Section838FouNoise
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace Section811
theorem gauss_strip_v {v : ℝ≥0} (hv : v ≠ 0) (t : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (gaussianReal 0 v).real {x | |x - t| ≤ d} ≤ 2 * d / Real.sqrt (2 * π * v) := by
  have eqs : {x : ℝ | |x - t| ≤ d} = Set.Icc (t - d) (t + d) := by
    ext x; simp only [Set.mem_setOf_eq, Set.mem_Icc, abs_le]; constructor <;>
      rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  rw [eqs, measureReal_def, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg (fun x => gaussianPDFReal_nonneg 0 v x))]
  have b : ∀ x, gaussianPDFReal 0 v x ≤ (Real.sqrt (2 * π * v))⁻¹ := fun x => by
    simp only [gaussianPDFReal_def, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  refine (integral_mono (integrable_gaussianPDFReal 0 v).restrict
    (integrableOn_const.mpr (Or.inr measure_Icc_lt_top)) b).trans_eq ?_
  rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith : t - d ≤ t + d), smul_eq_mul]
  ring

end Section811
namespace EvenFit.One.Refit
open Section811
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)
def smoothed (ν:ProbabilityMeasure ℝ) (v:ℝ≥0) (q:Vec k):=
  ∫ y in orthant q,smDens (sample ν n) (fun _=>1) (refitTrial P F J x t r α) v y

def model (ν:ProbabilityMeasure ℝ) (A:Fin k→Vec p) (v:ℝ≥0) (q:Vec k):=
  ∫ y in orthant q,smDens (fitStd p) (density P F J x t r α ν (fitDual P J A)) (fitFactor A) v y


theorem fit_standard_law (A:Fin k→Vec p) (R:Table k) (diag:∀i,R i i=1)
    (fac:∀j l,(∑ i,A j i*A l i)=R j l) (j:Fin k) :
    (fitStd p).map (fun w=>fitFactor A w j)=gaussianReal 0 1:=by
  let V:Matrix (Fin p) (Fin p) ℝ:=fun _=> A j
  have d:∀i, (V * V.transpose) i i=1:=fun _=>(fac j j).trans (diag j)
  have q:=WildCountSupport.ProjectedSandwich.factorLaw_marginal V d 0
  have h:Measurable V.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) h] at q
  exact q

theorem herm_meas (m:Fin p→ℕ):Measurable (fitHerm m) :=
  Finset.measurable_prod _ fun i _ => (he_measurable _).comp (measurable_pi_apply i)

attribute [local fun_prop] herm_meas
theorem density_meas (ν:ProbabilityMeasure ℝ) (D:Fin k→Vec p):
    Measurable (density P F J x t r α ν D):=by
  unfold density fitSigned EvenFit.fitSigned rowSkew fitLinear fitCubic fitQuadratic
  fun_prop

theorem density_mem (ν:ProbabilityMeasure ℝ) (D:Fin k→Vec p):
    MemLp (density P F J x t r α ν D) 2 (fitStd p):=
  (fit_signed_mem D (raw J x-pop J P) t J x).add
    (memLp_finset_sum _ fun i _=>memLp_finset_sum _ fun j _=>memLp_finset_sum _ fun l _=>
      (fit_quadratic_mem (D j) (D l)).const_mul (coeff P F J x r α ν i j))

theorem model_remove (ν:ProbabilityMeasure ℝ) (data:dataClass P M κ U)
    (A:Fin k→Vec p) (fac:∀ j l,(∑ i,A j i*A l i) = pop J P j l)
    (q:Vec k) {d:ℝ} (dp:0<d) {v:ℝ≥0} (hv:v≠0) :
    |approximation P F J x t r α ν A q - model P F J x t r α ν A v q| ≤
      sizeL2 P F J x t r α ν A * (√(k*(2*d/√(2*π))) + k*(v/d^2)) := by
  let D:=fitDual P J A
  have sc := noise_removal (fitStd p) _ (density_meas P F J x t r α ν D)
    (density_mem P F J x t r α ν D)
    (fitFactor A) (by unfold fitFactor;fun_prop) hv q dp
  refine sc.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt ?_) _)
    (sqrt_nonneg _))
  have b (j : Fin k) : (fitStd p).real {x | |fitFactor A x j - q j| ≤ d} ≤
      2*d/√(2*π) := by
    have hm : Measurable (fun w => fitFactor A w j) := by unfold fitFactor; fun_prop
    have hs : MeasurableSet {y : ℝ | |y - q j| ≤ d} :=
      measurableSet_le (((measurable_id.sub_const _).abs)) measurable_const
    have e := map_measureReal_apply hm hs (μ := fitStd p)
    rw [fit_standard_law A (pop J P) (fun j=>(gaussian_class_from_data P data).1 (J j) |>.2) fac] at e
    have m := gauss_strip_v (show (1:ℝ≥0) ≠ 0 by norm_num) (q j) dp.le
    rw [e] at m
    simpa using m

  simpa using sum_le_sum (s:=univ) (fun j _=>b j)
#print axioms model_remove
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
