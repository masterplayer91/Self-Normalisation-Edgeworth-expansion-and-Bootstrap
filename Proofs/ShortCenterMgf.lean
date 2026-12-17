import MixSplitBasic
import SampleLaplace

/-! Uniform positive and negative moment generating function bounds
for each clipped coordinate of an arbitrary residual prefix. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

private theorem clip_eq (np : 0 < n) (x : Vec p) (j : Fin p) (a : ℝ) (ha : |a| = 1) :
    a * (dataStep n x).1 j = CoarseSample.cut (a*stepSize n*x j) := by
  have hp : 0 < √(n:ℝ) := by positivity
  have e : |a*stepSize n*x j| ≤ 1 ↔ |x j| ≤ √(n:ℝ) := by
    rw [abs_mul,abs_mul,ha,one_mul,stepSize,abs_of_pos (inv_pos.mpr hp),
      inv_mul_le_iff₀ hp,mul_one]
  simp only [dataStep,Pi.smul_apply,smul_eq_mul,cutVec,EndpointVariance.truncate,CoarseSample.cut,e]
  split <;> ring

theorem sample_mgf (np : 0 < n) (k : ℕ) (P : RowLaw p) (std : standardRows P)
    (mom : momentBound P q M) (q3 : 3 ≤ q) (m0 : 0 ≤ M) (j : Fin p) (a : ℝ)
    (ha : |a| = 1) :
    Integrable (fun x => exp (a*(samplePart k x).1 j)) (rawSample P n) ∧
    (∫ x, exp (a*(samplePart k x).1 j) ∂rawSample P n) ≤ exp 2 := by
  let μ := (P : Measure (Vec p))
  let g : Fin n → Vec p → ℝ := fun i x =>
    exp (if i.val < k then CoarseSample.cut (a*stepSize n*x j) else 0)
  have e (x : Rows n p) : exp (a*(samplePart k x).1 j) = ∏ i, g i (x i) := by
    unfold samplePart
    rw [Prod.fst_sum,Finset.sum_apply,mul_sum]
    unfold g
    rw [← Real.exp_sum]
    apply congrArg Real.exp
    apply sum_congr rfl
    intro i _
    by_cases h : i.val < k
    · simp only [if_pos h]; exact clip_eq np (x i) j a ha
    · simp [h]
  have row (i : Fin n) :
      Integrable (g i) μ ∧ (∫ y, g i y ∂μ) ≤ exp (2*stepSize n^2) := by
    by_cases h : i.val < k
    · simp only [g,if_pos h]
      constructor
      · have mf := (CoarseSample.cut_meas.comp
          (show Measurable fun x : Vec p => a*stepSize n*x j from measurable_const.mul (measurable_pi_apply j))).exp
        refine (integrable_const (exp 1)).mono' mf.aestronglyMeasurable (ae_of_all _ ?_)
        intro x
        simp only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
        apply Real.exp_le_exp.mpr
        unfold CoarseSample.cut
        split
        · exact (le_abs_self _).trans (by assumption)
        exact zero_le_one
      · have eq : a^2 = 1 := by rw [← sq_abs,ha,one_pow]
        have b := (CoarseSample.sample_laplace P j q3 m0 mom std (a*stepSize n)).1
        rw [mul_pow,eq,one_mul] at b
        exact b
    simp only [g,if_neg h,Real.exp_zero]
    refine ⟨integrable_const _,?_⟩
    rw [integral_const,measureReal_univ_eq_one,one_smul]
    exact Real.one_le_exp (by positivity)
  let ms : (i : Fin n) → MeasureSpace (Vec p) := fun _ => ⟨μ⟩
  simp_rw [e]
  constructor
  · exact @Integrable.fintype_prod_dep ℝ _ (Fin n) _ (fun _ => Vec p) g ms
      (fun _ => inferInstanceAs (SigmaFinite μ)) (fun i => (row i).1)
  · apply (@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => Vec p) g ms
      (fun _ => inferInstanceAs (SigmaFinite μ))).trans_le
    change (∏ i, ∫ y, g i y ∂μ) ≤ _
    apply (prod_le_prod (fun i _ => integral_nonneg (μ:=μ) (fun _ => (exp_pos _).le))
      (fun i _ => (row i).2)).trans_eq
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,stepSize,
      inv_pow,sq_sqrt (Nat.cast_nonneg n)]
    congr 1
    have np' : 0 < (n:ℝ) := by exact_mod_cast np
    field_simp

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.sample_mgf
