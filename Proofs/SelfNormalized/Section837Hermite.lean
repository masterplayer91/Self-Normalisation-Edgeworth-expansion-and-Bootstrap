import SelfNormalized.Section837Norm
import SelfNormalized.Section836Main
open Real MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section811
def he : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | 1 => fun x => x
  | 2 => fun x => x ^ 2 - 1
  | 3 => fun x => x ^ 3 - 3 * x
  | _ => fun _ => 0

theorem he_measurable (k : ℕ) : Measurable (he k) := by
  rcases k with _ | _ | _ | _ | k <;> simp only [he] <;> fun_prop
theorem gauss_exp_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul]
  have h := ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right t).const_mul
    ((Real.sqrt (2 * π * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (t ^ 2 / 2))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_assoc, ← Real.exp_add]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2; push_cast; ring

theorem gauss_integrableExpSet : integrableExpSet id (gaussianReal 0 1) = Set.univ := by
  ext t; simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true, id]
  exact gauss_exp_integrable t
theorem he_sq_le (a : ℕ) (x : ℝ) : he a x ^ 2 ≤ 10 * (1 + x ^ 6) := by
  have h2 : x ^ 2 ≤ 1 + x ^ 6 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x, sq_nonneg (x ^ 3)]
  have h4 : x ^ 4 ≤ 1 + x ^ 6 := by nlinarith [sq_nonneg (x ^ 2 - 1), sq_nonneg x, sq_nonneg (x ^ 3)]
  rcases a with _ | _ | _ | _ | a <;> simp only [he]
  · nlinarith [sq_nonneg (x ^ 3)]
  · nlinarith
  · nlinarith
  · nlinarith [sq_nonneg (x ^ 3), sq_nonneg x]
  · nlinarith [sq_nonneg (x ^ 3)]

end Section811
namespace EvenFit
open Section811
variable {p k n : ℕ}
def fitStd (p : ℕ) : Measure (Vec p) := Measure.pi fun _ => gaussianReal 0 1

instance fitStd_prob (p : ℕ) : IsProbabilityMeasure (fitStd p) := by
  unfold fitStd
  infer_instance
def fitHerm (m : Fin p → ℕ) (w : Vec p) := ∏ i, he (m i) (w i)
def fitIndex (i : Fin p) : Fin p → ℕ := fun j => if j = i then 1 else 0
def fitLinear (u : Vec p) (w : Vec p) := ∑ i,u i * fitHerm (fitIndex i) w
def fitQuadratic (u v : Vec p) (w : Vec p) :=
  ∑ i, ∑ j,u i*v j * fitHerm (fitIndex i + fitIndex j) w
def fitSigned (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (w : Vec p) :=
  1 + ((∑ j,∑ l,Δ j l/2 * fitQuadratic (D j) (D l) w) +
      ∑ j,(-t*Δ j j/2) * fitLinear (D j) w)
def fitDual (P : ProbabilityMeasure (Vec p)) (J : Fin k → Fin p) (A : Fin k → Vec p) :
    Fin k → Vec p := fun j i => ∑ m, (blockPopulation P J)⁻¹ j m * A m i

namespace One
def fitCubic (u v r : Vec p) (w : Vec p) :=
  ∑ i, ∑ j, ∑ l,u i*v j*r l * fitHerm (fitIndex i + fitIndex j + fitIndex l) w
def fitDirection (D : Fin k → Vec p) (u : Vec k) : Vec p := fun i => ∑ j,u j*D j i
def squareDir (t : ℝ) (u : Vec k) : Vec k := fun j => t/2*(u j)^2
def rowSkew (D : Fin k → Vec p) (t : ℝ) (u : Vec k) (w : Vec p) :=
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  (1/6)*fitCubic a a a w + (-1)*fitQuadratic a b w
def fitSigned (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) (w : Vec p) :=
  EvenFit.fitSigned D Δ t w + ∑ i, rowSkew D t (centeredDesign J x i) w

end One
end EvenFit
end OrdinaryWildThreeHalves
end
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open EvenFit Section811
def momentCost : ℝ := 1 + ∫ x : ℝ, 10*(1+x^6) ∂gaussianReal 0 1

theorem momentCost_one : 1 ≤ momentCost :=
  le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)

theorem he_square (i : ℕ) :
    Integrable (fun z => he i z ^2) (gaussianReal 0 1) ∧
    (∫ z,he i z ^2 ∂gaussianReal 0 1) ≤ momentCost^i := by
  have a : (0:ℝ) ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet,interior_univ]; trivial
  have b : Integrable (fun z : ℝ => z^6) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet a 6
  have c : Integrable (fun z : ℝ => 10*(1+z^6)) (gaussianReal 0 1) :=
    ((integrable_const 1).add b).const_mul 10
  have v : Integrable (fun z => he i z ^2) (gaussianReal 0 1) := by
    refine c.mono' ((he_measurable i).pow_const 2).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_of_nonneg (sq_nonneg _)]
    exact he_sq_le i z
  refine ⟨v,?_⟩
  cases i with
  | zero => simp [he]
  | succ i =>
    have up := integral_mono v c (he_sq_le (i+1))
    refine up.trans (le_trans (b:=momentCost^1) ?_ (pow_le_pow_right₀ momentCost_one (by omega)))
    rw [pow_one]
    exact le_add_of_nonneg_left zero_le_one

theorem hermite_sq (m : Fin p → ℕ) (deg : ∑ i,m i ≤ 3) :
    Sq (fitStd p) (fitHerm m) (momentCost^3) := by
  have h := zero_lt_one.trans_le momentCost_one
  have meas : Measurable (fitHerm m) := Finset.measurable_prod _ (fun i _ =>
    (he_measurable _).comp (measurable_pi_apply i))
  refine ⟨by positivity,(memLp_two_iff_integrable_sq meas.aestronglyMeasurable).mpr ?_,?_⟩
  · simp only [fitHerm,← Finset.prod_pow]
    exact @Integrable.fintype_prod ℝ _ (Fin p) _ ℝ (fun i y => he (m i) y ^ 2)
      ⟨gaussianReal 0 1⟩ (inferInstanceAs (SigmaFinite (gaussianReal 0 1))) fun i => (he_square _).1
  let ms : ∀ _ : Fin p, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
  let sf : ∀ i, @SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume :=
    fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1))
  simp only [fitHerm,← Finset.prod_pow]
  refine le_trans (le_of_eq (@integral_fintype_prod_eq_prod ℝ _ (Fin p) _ (fun _ => ℝ)
    (fun i x => he (m i) x ^ 2) ms sf)) ?_
  refine (prod_le_prod (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    (fun i _ => (he_square (m i)).2)).trans ?_
  rw [Finset.prod_pow_eq_pow_sum,←pow_mul]
  exact pow_le_pow_right₀ momentCost_one (by omega)
#print axioms hermite_sq
end OrdinaryWildThreeHalves.Calibration.Endpoints
