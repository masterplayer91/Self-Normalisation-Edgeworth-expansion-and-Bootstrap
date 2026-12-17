import SelfNormalized.Section821LipLayer
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

def dualSum (V:Fin k→Vec p):Vec p:=fun i=>∑j,V j i
def radialSlope (A V:Fin k→Vec p) (s:ℝ) :=
  -(∫ w in shellEvent A s,fitLinear (dualSum V) w ∂fitStd p)

theorem dualSum_energy (V:Fin k→Vec p) (hv:∀i,energy (V i)≤1/κ):
    energy (dualSum V)≤(k:ℝ)^2*(1/κ):=by
  have c(i:Fin p):(dualSum V i)^2≤(k:ℝ)*(∑j,V j i^2):=by
    simpa [dualSum] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun j=>V j i)
  refine (sum_le_sum (s:=univ) fun i _=>c i).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun j _=>hv j) (Nat.cast_nonneg k)).trans_eq ?_
  simp [sq,mul_assoc]

theorem radial_lower (A V:Fin k→Vec p) (hd:∀i j,(∑l,V i l*A j l)=if i=j then 1 else 0)
    (s t:ℝ):
    (fitStd p).real (shellEvent A s)+radialSlope A V s*(t-s)-
     ((t-s)^2*energy (dualSum V)/2)*(fitStd p).real (shellEvent A s)
      ≤ (fitStd p).real (shellEvent A t) :=by
  let v:=dualSum V
  let h:=fun i=>(s-t)*v i
  let E:=shellEvent A s
  have a(j):fitFactor A h j=s-t:=by
    have z:(∑i,v i*A j i)=1:=by
      unfold v dualSum
      simp only [sum_mul]
      rw [sum_comm]
      simp [hd]
    unfold fitFactor h
    rw [show (∑i,A j i*((s-t)*v i))=(s-t)*(∑i,v i*A j i) by
      rw [mul_sum];exact sum_congr rfl fun _ _=>by ring,z,mul_one]
  have b:{g | h+g∈E}=shellEvent A t:=by
    ext g
    change (∀i,s≤fitFactor A (h+g) i) ↔ (∀i,t≤fitFactor A g i)
    apply forall_congr';intro i
    rw [show fitFactor A (h+g) i=fitFactor A h i+fitFactor A g i by
      simp [fitFactor,mul_add,sum_add_distrib],a]
    constructor <;> intro u <;>linarith only [u]
  have c:=(translated_mass h E (shell_meas A s))
  rw [b] at c
  let d:=(s-t)^2*energy v/2
  have i:IntegrableOn (fun w=>(s-t)*fitLinear v w) E (fitStd p):=
    (((fit_linear_l2 v).mem.integrable (by norm_num)).const_mul _).integrableOn
  have j:IntegrableOn (fun _:Vec p=>d) E (fitStd p):=integrable_const _
  have one:IntegrableOn (fun _:Vec p=>(1:ℝ)) E (fitStd p):=integrable_const _
  have u:=integral_mono (μ:=(fitStd p).restrict E) ((i.sub j).add one)
    (shell_like_int h).integrableOn (fun w=>by unfold h;rw [shell_like];exact add_one_le_exp _)
  erw [integral_add (i.sub j) one,integral_sub i j,integral_const_mul,setIntegral_const,
    setIntegral_const,smul_eq_mul,smul_eq_mul] at u
  change (fitStd p).real _=(∫w in E,likelihood h w ∂fitStd p) at c
  rw [c]
  refine le_trans ?_ u
  unfold d E v radialSlope
  exact le_of_eq (by ring)

theorem shell_linear {A:Fin k→Vec p} {E:Set (Vec p)} {m:ℝ} (hb:2≤B)
    (he:shellBound A E B m) (v:Vec p) (hv:energy v≤1/κ)
    (hd:∀i,|∑j,v j*A i j|≤1):
    |∫ w in E,fitLinear v w ∂fitStd p| ≤ (shellVar κ+1)*B*m:=by
  have bp:0<B:=by linarith
  have u:=shell_sq hb he v hv hd
  have q:=shell_zero bp he
  have c:IntegrableOn (fun _:Vec p=>B^2) E (fitStd p):=integrable_const _
  have i:IntegrableOn (fitLinear v) E (fitStd p):=
    ((fit_linear_l2 v).mem.integrable (by norm_num)).integrableOn
  have j:IntegrableOn (fun w=>fitLinear v w^2) E (fitStd p):=
    (fit_linear_l2 v).intg.integrableOn
  have d:=integral_mono (μ:=(fitStd p).restrict E) (i.abs.const_mul B) (j.add c)
    (fun w=>show B*|fitLinear v w|≤fitLinear v w^2+B^2 by
      nlinarith [sq_nonneg (B-|fitLinear v w|),sq_abs (fitLinear v w),sq_nonneg B])
  erw [integral_const_mul, integral_add j c,setIntegral_const,smul_eq_mul] at d
  apply le_of_mul_le_mul_left _ bp
  refine (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs bp.le).trans (d.trans ?_)
  linarith only [u,mul_le_mul_of_nonneg_right q (sq_nonneg B)]

theorem radial_lip {A V:Fin k→Vec p} {m:ℝ} (hb:2≤B)
    (he:shellBound A (shellEvent A s \ shellEvent A t) B m)
    (en:∀j,energy (V j)≤1/κ) (hd:∀i j,(∑l,V i l*A j l)=if i=j then 1 else 0) (st:s≤t):
    |radialSlope A V t - radialSlope A V s| ≤ k*((shellVar κ+1)*B*m):=by
  let E:=shellEvent A s \ shellEvent A t
  have e:(fun w=>fitLinear (dualSum V) w)=fun w=>∑j,fitLinear (V j) w:=by
    funext w
    simp only [fitLinear,dualSum,sum_mul]
    exact sum_comm
  have b(j):|∫w in E,fitLinear (V j) w ∂fitStd p|≤(shellVar κ+1)*B*m:=
    shell_linear hb he _ (en j) (by intro i;rw [hd];split_ifs<;>simp)
  unfold radialSlope
  rw [neg_sub_neg,←integral_diff (shell_meas A t)
    ((fit_linear_l2 _).mem.integrable (by norm_num)).integrableOn (shell_sub A st)]
  change |∫ w in E,fitLinear (dualSum V) w ∂fitStd p| ≤ _
  rw [e,integral_finset_sum _ (fun j _=>((fit_linear_l2 (V j)).mem.integrable (by norm_num)).integrableOn)]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _=>b j).trans_eq (by simp))

end OrdinaryWildThreeHalves.EvenFit
