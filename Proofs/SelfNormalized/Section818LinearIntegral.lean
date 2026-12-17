import SelfNormalized.Section818LargeResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def fitSlope (D:Fin k→Vec p) (t:ℝ) (Δ:Table k) (w:Vec p):=fitSigned D Δ t w -1

theorem slope_int (D:Fin k→Vec p) (t:ℝ) (Δ:Table k) (E:Set (Vec p)):
    IntegrableOn (fitSlope D t Δ) E (fitStd p):=
  (((fit_signed_mem D Δ t).integrable (by norm_num)).sub (integrable_const 1)).integrableOn

def orthantSlope (D:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)): Table k→ₗ[ℝ] ℝ where
  toFun Δ := ∫w in E, fitSlope D t Δ w ∂fitStd p
  map_add' a b := by
    rw [← integral_add (slope_int D t a E) (slope_int D t b E)]
    apply integral_congr_ae
    filter_upwards with w
    simp only [fitSlope,fitSigned,Pi.add_apply,add_div,mul_add,add_mul,sum_add_distrib]
    ring
  map_smul' a b := by
    simp only [RingHom.id_apply,smul_eq_mul]
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with w
    simp only [fitSlope,fitSigned,Pi.smul_apply,smul_eq_mul,add_sub_cancel_left,mul_add,
      mul_sum]
    congr 1
    · apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      ring
    · apply sum_congr rfl;intro i _
      ring

theorem slope_expansion (D:Fin k→Vec p) (t:ℝ) (Δ:Table k) (E:Set (Vec p)):
    (∫w in E, fitSigned D Δ t w ∂fitStd p)=(fitStd p).real E + orthantSlope D t E Δ:=by
  change _ = _ + ∫w in E, fitSlope D t Δ w ∂fitStd p
  have a:IntegrableOn (fitSigned D Δ t) E (fitStd p):=
    ((fit_signed_mem D Δ t).integrable (by norm_num)).integrableOn
  unfold fitSlope
  rw [integral_sub a (integrable_const _),setIntegral_const,smul_eq_mul,mul_one]
  ring

def rotateTable (o:Orient p) (J:Fin k→Fin p):Table p→ₗ[ℝ]Table k where
  toFun D i j:=pm (o (J i))*pm (o (J j))*D (J i) (J j)
  map_add' _ _:=by ext;simp [mul_add]
  map_smul' _ _:=by ext;simp;ring

def gramDiff (P:ProbabilityMeasure (Vec p)) (x:Rows n p):=raw id x-pop id P

theorem rotate_diff (s:Orient p) (J:Fin k→Fin p) (x:Rows n p) (P:ProbabilityMeasure (Vec p)):
    raw J (rows s x)-pop J (law s P)=rotateTable s J (gramDiff P x):=by
  let q:=fun i j=>pm (s (J i))*pm (s (J j))
  have h(i j:Fin k):pop J (law s P) i j=q i j *pop J P i j:=by
    unfold pop law
    rw [ProbabilityMeasure.toMeasure_map,integral_map (reflect_meas s).aemeasurable
      (by apply Measurable.aestronglyMeasurable;fun_prop),←integral_const_mul]
    apply integral_congr_ae;filter_upwards with y
    unfold reflect q;ring
  have e(i j:Fin k):raw J (rows s x) i j=q i j*raw J x i j:=by
    unfold raw;rw [←mul_div_assoc,mul_sum]
    congr 1;apply sum_congr rfl;intro l _
    unfold rows reflect q;ring
  ext i j
  rw [Pi.sub_apply,Pi.sub_apply,e,h,←mul_sub]
  rfl

end OrdinaryWildThreeHalves.EvenFit
end
