import SelfNormalized.Section819MaskSquare
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

def slopeCoeff (k:ℕ) (b t L:ℝ) :=
  ((k:ℝ)^2+k)*(2*(4*b^2+32)+L+t^2)

theorem slope_coeff_nn (k:ℕ) (b t:ℝ) (ln:0≤L):0≤slopeCoeff k b t L:=by
  unfold slopeCoeff; positivity

theorem mask_orthant {q b:ℝ} (t:ℝ) (hq:1≤q) (hb:0≤b) (ln:0≤L)
    (E:Set (Vec p)) (hp:0<(fitStd p).real E)
    (he:q^2*L/2-q*b≤log ((fitStd p).real E))
    (V:Fin k→Vec p) (en:∀j,energy (V j)≤L) (Δ:Table k) :
    |orthantSlope V t E Δ| ≤
    slopeCoeff k b t L * √(total Δ) * (fitStd p).real E:=by
  let m:=(fitStd p).real E
  let R:=4*b^2+32
  let T:=2*R+L+t^2
  have sq(j:Fin k):(∫ w in E,fitLinear (V j) w ^ 2 ∂fitStd p) ≤ R*m:=
    mask_sq_mean _ hq hb E hp (le_trans (by gcongr;exact en j) he)
  have ii(j:Fin k):IntegrableOn (fun w=>fitLinear (V j) w ^ 2) E (fitStd p):=
    (fit_linear_l2 _).intg.integrableOn
  have quad(i j:Fin k):|∫w in E,fitQuadratic (V i) (V j) w ∂fitStd p| ≤T*m:=by
    have c:IntegrableOn (fun _:Vec p=>L) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      (((fit_quadratic_l2 (V i) (V j)).mem.integrable (by norm_num)).abs.integrableOn)
      (((ii i).add (ii j)).add c) (fun w=>mask_quad_abs (en i) (en j) w)
    erw [integral_add ((ii i).add (ii j)) c, integral_add (ii i) (ii j),setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    unfold T m

    linarith only [h,sq i,sq j,mul_nonneg (sq_nonneg t) hp.le]
  have lin(j:Fin k): |∫w in E,t*fitLinear (V j) w ∂fitStd p| ≤T*m:=by
    have c:IntegrableOn (fun _:Vec p=>t^2) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      ((((fit_linear_l2 (V j)).mem.integrable (by norm_num)).const_mul t).abs.integrableOn)
      ((ii j).add c) (fun w=>show |t*fitLinear (V j) w| ≤fitLinear (V j) w^2+t^2 by
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t+fitLinear (V j) w)],
          by nlinarith [sq_nonneg (t-fitLinear (V j) w)]⟩)
    erw [integral_add (ii j) c,setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    have rn:0≤R:=by unfold R;positivity
    unfold T m
    linarith only [h,sq j,mul_nonneg rn hp.le,mul_nonneg ln hp.le]

  let f:=fun i j w=>Δ i j/2*fitQuadratic (V i) (V j) w
  let g:=fun j w=>(-t*Δ j j/2)*fitLinear (V j) w
  have fi(i j):IntegrableOn (f i j) E (fitStd p):=
    (((fit_quadratic_l2 _ _).mem.integrable (by norm_num)).const_mul _).integrableOn
  have fj(i):IntegrableOn (fun w=>∑j,f i j w) E (fitStd p):=
    integrable_finset_sum _ (fun j _=>fi i j)
  have gi(j):IntegrableOn (g j) E (fitStd p):=
    (((fit_linear_l2 _).mem.integrable (by norm_num)).const_mul _).integrableOn
  have bnd(i j:Fin k):|Δ i j/2| ≤ √(total Δ):=by
    rw [abs_div,abs_of_pos (by norm_num: (0:ℝ)<2)]
    linarith only [entry Δ i j,abs_nonneg (Δ i j)]
  have fb(i j):|∫w in E,f i j w ∂fitStd p|≤√(total Δ)*(T*m):=by
    unfold f; rw [integral_const_mul,abs_mul]
    exact mul_le_mul (bnd i j) (quad i j) (abs_nonneg _) (sqrt_nonneg _)
  have gb(j):|∫w in E,g j w ∂fitStd p|≤√(total Δ)*(T*m):=by
    have z:=mul_le_mul (bnd j j) (lin j) (abs_nonneg _) (sqrt_nonneg _)
    rw [integral_const_mul,abs_mul t,abs_div] at z
    unfold g
    rw [integral_const_mul,abs_mul,abs_div,abs_mul,abs_neg]
    convert z using 1
    ring
  change |∫w in E,fitSlope V t Δ w ∂fitStd p|≤_
  simp only [fitSlope,fitSigned,add_sub_cancel_left]
  change |∫w in E,(∑i,∑j,f i j w)+(∑j,g j w) ∂fitStd p|≤_
  rw [integral_add (integrable_finset_sum _ (fun i _=>fj i)) (integrable_finset_sum _ (fun j _=>gi j)),
    integral_finset_sum _ (fun i _=>fj i),integral_finset_sum _ (fun j _=>gi j)]
  have fsum(i):|∫w in E,∑j,f i j w ∂fitStd p|≤∑_:Fin k,√(total Δ)*(T*m):=by
    rw [integral_finset_sum _ (fun j _=>fi i j)]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _=>fb i j))
  refine (abs_add_le ..).trans ((add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun i _=>fsum i))) ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum (fun j _=>gb j)))).trans_eq ?_)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T,R,m,slopeCoeff];ring

end OrdinaryWildThreeHalves.EvenFit
