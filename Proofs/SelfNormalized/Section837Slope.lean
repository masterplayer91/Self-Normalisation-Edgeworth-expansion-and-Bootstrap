import SelfNormalized.Section837Admitted
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 4500000
variable {k n p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ U c t s z L b q : ℝ}
def resample {n p} (x : Rows n p) (w : Vec n) : Rows n p :=
  fun i j => w i * (x i j - (∑ k, x k j) / n)
def truncOrder (r : ℝ) : ℕ := ⌈4*log (exp 1/r)⌉₊
def coordinateEmpiricalSquare {p n:ℕ} (j:Fin p) (x:Rows n p):ℝ:=(∑i,x i j^2)/n
def flatCut {k:ℕ} (t:ℝ):Vec k:=fun _=>t

namespace EvenFit
open Section811
def fitFactor (A : Fin k → Vec p) (w : Vec p) : Vec k := fun j => ∑ i, A j i*w i
def fitTrial (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (u : ℝ × Vec n) : Vec k :=
  fun j => t/2 + (u.1*(∑ i,resample x u.2 i (J j))/√n -
      t/2*coordinateEmpiricalSquare (J j) (resample x u.2))
theorem fit_hermite_mem (m : Fin p → ℕ) : MemLp (fitHerm m) 2 (fitStd p) := by
  have hm : Measurable (fitHerm m) := Finset.measurable_prod _ (fun i _ =>
    (he_measurable _).comp (measurable_pi_apply i))
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr

  have hi (i : Fin p) : Integrable (fun y => he (m i) y ^ 2) (gaussianReal 0 1) :=
    (Calibration.Endpoints.he_square _).1
  simp only [fitHerm, ←Finset.prod_pow]
  exact @Integrable.fintype_prod ℝ _ (Fin p) _ ℝ (fun i y => he (m i) y ^ 2)
    ⟨gaussianReal 0 1⟩ (inferInstanceAs (SigmaFinite (gaussianReal 0 1))) hi

theorem fit_signed_mem (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) :
    MemLp (fitSigned D Δ t) 2 (fitStd p) := by
  have h1 (u : Vec p) : MemLp (fitLinear u) 2 (fitStd p) :=
    memLp_finset_sum _ (fun i _ => (fit_hermite_mem (fitIndex i)).const_mul (u i))
  have h2 (u v : Vec p) : MemLp (fitQuadratic u v) 2 (fitStd p) :=
    memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ =>
      (fit_hermite_mem (fitIndex i + fitIndex j)).const_mul (u i*v j)))
  exact (memLp_const 1).add ((memLp_finset_sum _ (fun j _ => memLp_finset_sum _
    (fun l _ => (h2 (D j) (D l)).const_mul (Δ j l/2)))).add
      (memLp_finset_sum _ (fun j _ => (h1 (D j)).const_mul (-t*Δ j j/2))))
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

def gramDiff (P:ProbabilityMeasure (Vec p)) (x:Rows n p):=raw id x-pop id P
def affineLayer (f : Finset (Fin p) → ℝ) (m:ℕ):=
  ∑ J∈(univ:Finset (Fin p)).powersetCard m, f J

def affinePartial (f : Finset (Fin p) → ℝ) (m:ℕ):=
  ∑ i ∈ range m, (-1:ℝ)^i * affineLayer f i

namespace One
theorem fit_cubic_mem (u v r : Vec p) :
    MemLp (fitCubic u v r) 2 (fitStd p) :=
  memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ => memLp_finset_sum _
    (fun l _ => (fit_hermite_mem (fitIndex i + fitIndex j + fitIndex l)).const_mul
      (u i*v j*r l))))

theorem fit_quadratic_mem (u v : Vec p) :
    MemLp (fitQuadratic u v) 2 (fitStd p) :=
  memLp_finset_sum _ (fun i _ => memLp_finset_sum _ (fun j _ =>
    (fit_hermite_mem (fitIndex i + fitIndex j)).const_mul (u i*v j)))

theorem row_skew_mem (D : Fin k → Vec p) (t : ℝ) (u : Vec k) :
    MemLp (rowSkew D t u) 2 (fitStd p) := by
  let a := fitDirection D u
  let b := fitDirection D (squareDir t u)
  exact ((fit_cubic_mem a a a).const_mul (1/6 : ℝ)).add
    ((fit_quadratic_mem a b).const_mul (-1:ℝ))

theorem fit_signed_mem (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (J : Fin k → Fin p)
    (x : Rows n p) : MemLp (fitSigned D Δ t J x) 2 (fitStd p) :=
  (EvenFit.fit_signed_mem D Δ t).add (memLp_finset_sum _
    (fun i _ => row_skew_mem D t (centeredDesign J x i)))

def signedRawOrthant (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (q : Vec k) :=
  ∫ w in fitFactor A ⁻¹' orthant q, fitSigned (fitDual P J A) (raw J x - pop J P) t J x w ∂fitStd p
def baseSkew (V:Fin k→Vec p) (E:Set (Vec p)) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p):=
  (fitStd p).real E+∑i,∫w in E,rowSkew V t (centeredDesign J x i) w ∂fitStd p

theorem signed_split (V:Fin k→Vec p) (E:Set (Vec p)) (t:ℝ) (J:Fin k→Fin p)
    (x:Rows n p) (Δ:Table k):
    (∫w in E,fitSigned V Δ t J x w ∂fitStd p)=
    baseSkew V E t J x + orthantSlope V t E Δ:=by
  have i(i:Fin n):IntegrableOn (rowSkew V t (centeredDesign J x i)) E (fitStd p):=
    ((row_skew_mem ..).integrable (by norm_num)).integrableOn
  unfold fitSigned baseSkew
  rw [integral_add (((EvenFit.fit_signed_mem ..).integrable (by norm_num)).integrableOn)
      (integrable_finset_sum _ (fun j _=>i j)),integral_finset_sum _ (fun j _=>i j),slope_expansion]
  ring
def c3 (x:Rows n p) (j l r:Fin p) (i:Fin n):=
  centeredDesign id x i j*centeredDesign id x i l*centeredDesign id x i r

end One
#print axioms One.signed_split
end EvenFit
end OrdinaryWildThreeHalves
