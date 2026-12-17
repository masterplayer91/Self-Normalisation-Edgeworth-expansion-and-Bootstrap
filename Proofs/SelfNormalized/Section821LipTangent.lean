import SelfNormalized.Section821LipRadial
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

def radialConst (κ U:ℝ) := 1/κ + 2*shellConst κ U*(shellVar κ+1)
theorem radial_const_pos (kp:0<κ) (U:ℝ):0<radialConst κ U:=by
  have :=zero_lt_one.trans_le (shell_one kp U)
  unfold radialConst shellVar;positivity

theorem radial_taylor (A V:Fin k→Vec p) (kp:0<κ) (hb:2≤B)
    (en:∀j,energy (V j)≤1/κ) (hd:∀i j,(∑l,V i l*A j l)=if i=j then 1 else 0)
    {m:ℝ} (hs:shellBound A (shellEvent A s) B m) (ht:shellBound A (shellEvent A t) B m)
    (h₁:s≤t→shellBound A (shellEvent A s \ shellEvent A t) B (shellRate k κ U B*(t-s)*m))
    (h₂:t≤s→shellBound A (shellEvent A t \ shellEvent A s) B (shellRate k κ U B*(s-t)*m)):
    |(fitStd p).real (shellEvent A t)-(fitStd p).real (shellEvent A s)-
      radialSlope A V s*(t-s)| ≤ m*(1+k:ℝ)^2*(radialConst κ U*B^2*(t-s)^2):=by
  have bp:0<B:=by linarith
  have ms:=shell_zero bp hs
  have mt:=shell_zero bp ht
  have mn:0≤m:=measureReal_nonneg.trans ms
  have c0:0<shellConst κ U:=zero_lt_one.trans_le (shell_one kp U)
  have v0:0<shellVar κ:=by unfold shellVar;positivity
  have e0:0≤energy (dualSum V):=sum_nonneg fun _ _=>sq_nonneg _
  let D:=m*(1+k:ℝ)^2*B^2*(t-s)^2
  have dn:0≤D:=by unfold D;positivity
  have z(x:ℝ) (mx:x≤m):
      ((t-s)^2*energy (dualSum V)/2)*x ≤ D*(1/κ):=by
    have d:= (dualSum_energy V en).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 2) (by positivity))
    have d' : energy (dualSum V)/2 ≤ (1+k:ℝ)^2*(1/κ)*B^2:=
      le_trans (by linarith only [e0,d]) (le_mul_of_one_le_right (by positivity)
        (one_le_pow₀ (by linarith)))
    rw [mul_div_assoc]
    refine ((mul_le_mul_of_nonneg_left mx (by positivity)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left d' (sq_nonneg _)) mn)).trans_eq ?_
    unfold D;ring
  have diff:|radialSlope A V t - radialSlope A V s| ≤
      k*((shellVar κ+1)*B*(shellRate k κ U B*|t-s| *m)):=by
    rcases le_total s t with st|ts
    · rw [abs_of_nonneg (sub_nonneg.mpr st)]
      exact radial_lip hb (h₁ st) en hd st
    rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr ts)]
    exact radial_lip hb (h₂ ts) en hd ts
  have y:(radialSlope A V t - radialSlope A V s)*(t-s) ≤
      D*(2*shellConst κ U*(shellVar κ+1)):=by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine ((mul_le_mul_of_nonneg_right (diff.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (show (0:ℝ)≤1 by norm_num))
      (by unfold shellRate;positivity))) (abs_nonneg _))).trans_eq ?_
    unfold D shellRate
    rw [show (t-s)^2=|t-s|^2 by rw [sq_abs]]
    ring
  have a:=radial_lower A V hd s t
  have b:=radial_lower A V hd t s
  rw [show (s-t)^2=(t-s)^2 by ring] at b
  have nz:0≤D*(2*shellConst κ U*(shellVar κ+1)):=by positivity
  rw [show m*(1+k:ℝ)^2*(radialConst κ U*B^2*(t-s)^2)=D*radialConst κ U by unfold D;ring]
  unfold radialConst
  exact abs_le.mpr ⟨by linarith only [a,z _ ms,nz],by linarith only [b,z _ mt,y]⟩

def directionDerivative (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s:ℝ) (J:Finset (Fin p)) (o:Orient p):=
  let j:=coreIndex J
  let R:=fun i=>factor o A (j i)
  radialSlope R (fitDual (law o P) j R) s

theorem direction_taylor [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (hb:2≤B) (hr:1+|r|≤B) (hs:|s|+2≤B)
    (ht:|t|+2≤B) (rs:r≤s) (rt:r≤t) (J:Finset (Fin p)) (o:Orient p):
    |upperIntersection (factor o A) J t - upperIntersection (factor o A) J s-
       directionDerivative P A s J o*(t-s)| ≤
     exp (fitShift κ U)^J.card * upperIntersection (factor o A) J r *
      (1+J.card:ℝ)^2 * (radialConst κ U * B^2 * (t-s)^2):=by
  let Q:=law o P
  let F:=factor o A
  let j:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let H:Matrix (Fin J.card) (Fin J.card) ℝ:=(blockPopulation Q j)⁻¹
  let R:Matrix (Fin J.card) (Fin p) ℝ:=fun i=>F (j i)
  have d:=rotated o P data
  have f:=factor_ok o fac
  have sp:=population_block_inverse_spectrum Q d kp up j
  have ff: R*R.transpose=blockPopulation Q j:=by ext i l;exact f (j i) (j l)
  have en:=fit_dual_energy d kp up R j (fun i l=>f (j i) (j l))
  have hd:=fit_dual R (blockPopulation Q j) H (fun i l=>f (j i) (j l)) sp.2.1
  have h {a b:ℝ}:=shell_tilt (s:=a) (t:=b) R _ ff sp.1 kp up (fun z=>(sp.2.2.2 z).1)
    (fun z=>(sp.2.2.2 z).2) hb hr
  rw [←ordinary_Gaussian d F f J t,←ordinary_Gaussian d F f J s,
    population_intersection_precision Q d kp up F f J r]
  exact radial_taylor R _ kp hb en hd (h hs rs le_rfl).1 (h ht rt le_rfl).1
    (fun st=>(h hs rs st).2) (fun ts=>(h ht rt ts).2)

end OrdinaryWildThreeHalves.EvenFit
