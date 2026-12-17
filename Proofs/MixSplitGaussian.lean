import MixSplitBasic
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

theorem normal_split (m : ℕ) :
    (stdLaw p).map (fun z => √((m+1:ℕ):ℝ) • z) =
    ((stdLaw p).prod (stdLaw p)).map (fun z => √(m:ℝ) • z.1 + z.2) := by
  let D := fun k : ℕ => √(k:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ)
  have sq (k : ℕ) : D k * (D k).transpose = (k:ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
    unfold D
    rw [Matrix.transpose_smul,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
      Matrix.transpose_one,smul_smul,← pow_two,sq_sqrt (Nat.cast_nonneg k)]
  have dec : D (m+1) * (D (m+1)).transpose =
      D m * (D m).transpose + Matrix.diagonal (fun _ => (1:ℝ)^2) := by
    rw [sq,sq,Nat.cast_add,Nat.cast_one,add_smul,one_smul,one_pow]
    rfl
  have mv (k : ℕ) (z : Vec p) : (D k).mulVec z = √(k:ℝ) • z := by
    unfold D
    rw [Matrix.smul_mulVec_assoc,Matrix.one_mulVec]
  ext S hs
  rw [Measure.map_apply (by fun_prop) hs, Measure.map_apply (by fun_prop) hs]
  have g := GrowingGaussian.gaussian_factor_split (D (m+1)) (D m) 1 dec S hs
  have fe (k : ℕ) : (D k).mulVec = (fun z => √(k:ℝ) • z) := funext (mv k)
  simp only [fe,one_smul,measureReal_def] at g
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp g

theorem gaussian_shift (A : Matrix (Fin p) (Fin p) ℝ) (n m : ℕ)
    (F : State p → ℝ) (mf : Measurable F) (bd : ∀ v, |F v| ≤ 1) :
    (∫ z, F (gaussianPart A n (m+1) z) ∂stdLaw p) =
      ∫ y, ∫ z, F (gaussStep n y + gaussianPart A n m z) ∂stdLaw p
        ∂(gaussLaw A : Measure (Vec p)) := by
  let G := fun x : Vec p => F ((stepSize n) • A.mulVec x,
    (stepSize n)^2 • (fun _ => ((m+1:ℕ):ℝ)))
  have gm : Measurable G := mf.comp ((measurable_const.smul (mat_meas A)).prodMk measurable_const)
  let H := fun z : Vec p × Vec p => G (√(m:ℝ) • z.1 + z.2)
  have mh : Measurable H := gm.comp (by fun_prop : Measurable
    (fun z : Vec p × Vec p => √(m:ℝ) • z.1 + z.2))
  have ih : Integrable H ((stdLaw p).prod (stdLaw p)) := by
    apply (integrable_const (1:ℝ)).mono' mh.aestronglyMeasurable
    refine ae_of_all _ fun z => ?_
    rw [Real.norm_eq_abs]; exact bd _
  have he (y z : Vec p) : H (z,y) = F (gaussStep n (A.mulVec y) + gaussianPart A n m z) := by
    unfold H G
    apply congrArg F
    apply Prod.ext
    · simp only [gaussStep,gaussianPart,Prod.fst_add,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add]
      exact add_comm _ _
    · funext j
      simp only [gaussStep,gaussianPart,Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      ring
  have e : (∫ x, G x ∂(stdLaw p).map (fun z => √((m+1:ℕ):ℝ) • z)) =
      ∫ x, G x ∂((stdLaw p).prod (stdLaw p)).map (fun z => √(m:ℝ) • z.1 + z.2) := by
    rw [normal_split]
  rw [integral_map (by fun_prop) gm.aestronglyMeasurable,
    integral_map (by fun_prop) gm.aestronglyMeasurable] at e
  change _ = ∫ z, H z ∂(stdLaw p).prod (stdLaw p) at e
  rw [integral_prod_symm _ ih] at e
  simp_rw [he] at e
  have ea (z : Vec p) : G (√((m+1:ℕ):ℝ) • z) = F (gaussianPart A n (m+1) z) := by
    simp [G,Matrix.mulVec_smul,gaussianPart]
  simp_rw [ea] at e
  have mm : Measurable (fun z : Vec p × Vec p => F (gaussStep n z.1 + gaussianPart A n m z.2)) :=
    mf.comp (((gauss_meas n).comp measurable_fst).add ((part_meas A n m).comp measurable_snd))
  change _ = ∫ y, ∫ z, F (gaussStep n y + gaussianPart A n m z) ∂stdLaw p
      ∂(stdLaw p).map A.mulVec
  rw [integral_map (mat_meas A).aemeasurable
    (mm.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).aestronglyMeasurable]
  exact e

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.gaussian_shift
