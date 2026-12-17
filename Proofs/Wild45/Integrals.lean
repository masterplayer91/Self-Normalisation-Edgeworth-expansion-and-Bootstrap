import Wild45.Mixture
import Wild45.Gaussian
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


def scalar (Q : RowLaw 1) := (Q : Measure (Vec 1)).map (fun y => y 0)
instance (Q : RowLaw 1) : IsProbabilityMeasure (scalar Q) :=
  isProbabilityMeasure_map (measurable_pi_apply 0).aemeasurable

theorem mix {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (A : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) (f : ℝ → E) (fm : Measurable f)
    (fi : ∀ c : ℝ, Integrable (fun z => f (z+c)) N01) :
    Integrable f (scalar (P A r r1)) ∧
    (∫ z, f z ∂scalar (P A r r1)) =
      (1-r) • (∫ z, f z ∂N01) + (r/2) • (∫ z, f (z+(-A)) ∂N01) +
      (r/2) • (∫ z, f (z+A) ∂N01) := by
  have sh (c : ℝ) : N01.map (fun z => z+c) = gaussianReal c 1 := by
    unfold N01
    rw [gaussianReal_map_add_const, zero_add]
  have si (c : ℝ) : Integrable f (gaussianReal c 1) := by
    rw [←sh]
    exact (integrable_map_measure fm.aestronglyMeasurable
      (by fun_prop : Measurable (fun z : ℝ => z+c)).aemeasurable).mpr (fi c)
  have se (c : ℝ) : (∫ z, f z ∂gaussianReal c 1) = ∫ z, f (z+c) ∂N01 := by
    rw [←sh, integral_map (by fun_prop : Measurable (fun z : ℝ => z+c)).aemeasurable
      fm.aestronglyMeasurable]
  unfold scalar
  rw [projection A r r0 r1]
  have i := (si 0).smul_measure (ENNReal.ofReal_ne_top (r:=1-r))
  have j := (si (-A)).smul_measure (ENNReal.ofReal_ne_top (r:=r/2))
  have k := (si A).smul_measure (ENNReal.ofReal_ne_top (r:=r/2))
  refine ⟨(i.add_measure j).add_measure k, ?_⟩
  rw [integral_add_measure (i.add_measure j) k, integral_add_measure i j,
      integral_smul_measure, integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal (sub_nonneg.mpr r1), ENNReal.toReal_ofReal (show 0 ≤ r/2 by positivity),
      se (-A), se A]

open OrdinaryWildThreeHalves.Section811

theorem normal_mean : ∫ z, z ∂N01 = 0 := by
  have h := gauss_exp_moment 1 (by norm_num) 0
  simp [gaussP] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem normal_i : Integrable (fun z => z) N01 := by
  apply Integrable.mono' (gauss_pow_exp_integrable 1 0).norm measurable_id.aestronglyMeasurable
  filter_upwards with z
  simp [Complex.norm_real]

theorem normal_i2 : Integrable (fun z => z^2) N01 := by
  refine (gauss_pow_exp_integrable 2 0).norm.congr (ae_of_all _ fun z => ?_)
  simp [Complex.norm_real, sq_abs]

theorem mean (A : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    Integrable (fun z => z) (scalar (P A r r1)) ∧
    (∫ z, z ∂scalar (P A r r1)) = 0 := by
  have h := mix A r0 r1 (fun z => z) measurable_id
    (fun c => normal_i.add (integrable_const c))
  refine ⟨h.1, h.2.trans ?_⟩
  simp [integral_add normal_i (integrable_const _), normal_mean]

theorem second (A : ℝ) (r0 : 0 ≤ r) (r1 : r ≤ 1) :
    Integrable (fun z => z^2) (scalar (P A r r1)) ∧
    (∫ z, z^2 ∂scalar (P A r r1)) = 1 + r*A^2 := by
  have si (c : ℝ) : Integrable (fun z => (z+c)^2) N01 := by
    simp_rw [add_sq]
    exact (normal_i2.add ((normal_i.const_mul 2).mul_const c)).add (integrable_const _)
  have se (c : ℝ) : (∫ z, (z+c)^2 ∂N01) = 1 + c^2 := by
    simp_rw [add_sq]
    have i := (normal_i.const_mul 2).mul_const c
    have ii : Integrable (fun z => z^2 + 2*z*c) N01 := normal_i2.add i
    rw [integral_add ii (integrable_const _), integral_add normal_i2 i,
        integral_mul_const, integral_const_mul, normal_mean, gauss_sq_integral]
    simp
  have h := mix A r0 r1 (fun z => z^2) (by fun_prop) si
  refine ⟨h.1, h.2.trans ?_⟩
  rw [se, se, gauss_sq_integral]
  simp only [smul_eq_mul]
  ring

end Wild45
#print axioms Wild45.mean
#print axioms Wild45.second
