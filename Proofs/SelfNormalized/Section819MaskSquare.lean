import SelfNormalized.Section819MaskMGF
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

theorem mask_sq_mean (v:Vec p) {q b:ℝ} (hq:1≤q) (hb:0≤b)
    (E:Set (Vec p)) (hp:0<(fitStd p).real E)
    (he:q^2*energy v/2-q*b≤log ((fitStd p).real E)):
    (∫ w in E,fitLinear v w ^ 2 ∂fitStd p) ≤
    (4*b^2+32)*(fitStd p).real E:=by
  have aux (r:ℝ) (sq:r^2=q^2):
      (∫w in E,exp (r*fitLinear v w-q*b) ∂fitStd p)≤(fitStd p).real E:=by
    obtain ⟨ii,ee⟩:=mask_mgf v r (q*b)
    refine (setIntegral_le_integral ii (Eventually.of_forall (fun _=>exp_nonneg _))).trans ?_
    rw [ee,sq]
    exact (exp_le_exp.mpr he).trans_eq (exp_log hp)
  have ip:=(mask_mgf v q (q*b)).1.integrableOn (s:=E)
  have im:=(mask_mgf v (-q) (q*b)).1.integrableOn (s:=E)
  have i0:IntegrableOn (fun _:Vec p=>4*b^2) E (fitStd p):=integrable_const _
  have w:=integral_mono (μ:=(fitStd p).restrict E) (fit_linear_l2 v).intg.integrableOn
    (i0.add ((ip.add im).const_mul 16)) (fun w=>mask_sq_point hq hb (fitLinear v w))
  erw [integral_add i0 ((ip.add im).const_mul 16),setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add ip im] at w
  linarith only [aux q rfl,aux (-q) (neg_sq _),w]

theorem mask_dot (v z:Vec p) (w:Vec p):
    fitQuadratic v z w = fitLinear v w * fitLinear z w - ∑i,v i * z i:=by
  simp only [fitQuadratic,fitLinear,herm_one_real,herm_two_real,mul_sub,mul_ite,mul_one,
    mul_zero,sum_sub_distrib,sum_ite_eq,Finset.mem_univ,if_true]
  rw [sum_mul]
  simp only [mul_sum]
  congr 1
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

theorem mask_quad_abs {v z:Vec p} (hv:energy v≤L) (hz:energy z≤L) (w:Vec p):
    |fitQuadratic v z w|≤fitLinear v w^2 + fitLinear z w^2 + L:=by
  have a:|∑i,v i * z i|≤L:=by
    apply (abs_sum_le_sum_abs ..).trans
    have h:∑i,|v i*z i|≤∑i,(v i^2 + z i^2)/2:=by
      apply sum_le_sum;intro i _
      exact abs_le.mpr ⟨by nlinarith [sq_nonneg (v i+z i)],by nlinarith [sq_nonneg (v i-z i)]⟩
    rw [←sum_div,sum_add_distrib] at h
    unfold energy at hv hz
    linarith
  rw [mask_dot]
  refine (abs_sub _ _).trans (add_le_add ?_ a)
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (fitLinear v w+fitLinear z w)],
    by nlinarith [sq_nonneg (fitLinear v w-fitLinear z w)]⟩

end OrdinaryWildThreeHalves.EvenFit
