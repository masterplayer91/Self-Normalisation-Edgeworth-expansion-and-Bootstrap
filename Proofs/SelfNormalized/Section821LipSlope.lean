import SelfNormalized.Section821LipTilt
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

theorem shell_aux {R m:ℝ} (t:ℝ) (rn:0≤R) (ln:0≤L)
    (E:Set (Vec p)) (hp:(fitStd p).real E≤m)
    (V:Fin k→Vec p) (en:∀j,energy (V j)≤L) (Δ:Table k)
    (sq:∀j:Fin k,(∫ w in E,fitLinear (V j) w ^ 2 ∂fitStd p) ≤ R*m) :
    |orthantSlope V t E Δ| ≤ ((k:ℝ)^2+k)*(2*R+L+t^2) * √(total Δ) * m:=by
  let T:=2*R+L+t^2
  have mn:0≤m:=measureReal_nonneg.trans hp
  have ii(j:Fin k):IntegrableOn (fun w=>fitLinear (V j) w ^ 2) E (fitStd p):=
    (fit_linear_l2 _).intg.integrableOn
  have quad(i j:Fin k):|∫w in E,fitQuadratic (V i) (V j) w ∂fitStd p| ≤T*m:=by
    have c:IntegrableOn (fun _:Vec p=>L) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      (((fit_quadratic_l2 (V i) (V j)).mem.integrable (by norm_num)).abs.integrableOn)
      (((ii i).add (ii j)).add c) (fun w=>mask_quad_abs (en i) (en j) w)
    erw [integral_add ((ii i).add (ii j)) c, integral_add (ii i) (ii j),setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    unfold T

    linarith only [h,sq i,sq j,mul_le_mul_of_nonneg_left hp ln,mul_nonneg (sq_nonneg t) mn]
  have lin(j:Fin k): |∫w in E,t*fitLinear (V j) w ∂fitStd p| ≤T*m:=by
    have c:IntegrableOn (fun _:Vec p=>t^2) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      ((((fit_linear_l2 (V j)).mem.integrable (by norm_num)).const_mul t).abs.integrableOn)
      ((ii j).add c) (fun w=>show |t*fitLinear (V j) w| ≤fitLinear (V j) w^2+t^2 by
        exact abs_le.mpr ⟨by nlinarith [sq_nonneg (t+fitLinear (V j) w)],
          by nlinarith [sq_nonneg (t-fitLinear (V j) w)]⟩)
    erw [integral_add (ii j) c,setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_

    unfold T
    linarith only [h,sq j,mul_nonneg rn mn,mul_nonneg ln mn,mul_le_mul_of_nonneg_left hp (sq_nonneg t)]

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
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,T];ring

def shellCost (κ:ℝ) := 2*shellVar κ+1/κ+1
theorem shell_cost_pos (kp:0<κ) : 0<shellCost κ:=by unfold shellCost shellVar;positivity

theorem shell_slope {A:Fin k→Vec p} {E:Set (Vec p)} {m:ℝ} (hb:2≤B)
    (he:shellBound A E B m) (V:Fin k→Vec p) (en:∀j,energy (V j)≤1/κ)
    (hd:∀i j,|∑l,V i l*A j l|≤1) (Δ:Table k) (kp:0<κ) (ht:|t|≤B):
    |orthantSlope V t E Δ| ≤ ((k:ℝ)^2+k)*(shellCost κ*B^2)*√(total Δ)*m:=by
  have bp:0<B:=by linarith
  have hp:=shell_zero bp he
  have mn:0≤m:=measureReal_nonneg.trans hp
  have z:=shell_aux t (show 0≤shellVar κ *B^2 by unfold shellVar;positivity)
    (one_div_nonneg.mpr kp.le) E hp V en Δ (fun i=>shell_sq hb he (V i) (en i) (hd i))
  have t2:=pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at t2
  have a:2*(shellVar κ*B^2)+1/κ+t^2≤shellCost κ*B^2:=by
    unfold shellCost
    linarith only [t2,le_mul_of_one_le_right (one_div_nonneg.mpr kp.le)
      (one_le_pow₀ (show 1≤B by linarith) (n:=2))]
  exact z.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left a (by positivity)) (sqrt_nonneg _)) mn)

theorem slope_linear (V:Fin k→Vec p) (Δ:Table k) (E:Set (Vec p)) (t s:ℝ):
    orthantSlope V t E Δ - orthantSlope V s E Δ =
      (t-s)*(orthantSlope V 1 E Δ - orthantSlope V 0 E Δ):=by
  change (∫w in E,fitSlope V t Δ w ∂fitStd p) - (∫w in E,fitSlope V s Δ w ∂fitStd p) =
    (t-s)*((∫w in E,fitSlope V 1 Δ w ∂fitStd p) - (∫w in E,fitSlope V 0 Δ w ∂fitStd p))
  rw [←integral_sub (slope_int ..) (slope_int ..),←integral_sub (slope_int ..) (slope_int ..),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  simp only [fitSlope,fitSigned,add_sub_cancel_left,add_sub_add_left_eq_sub,←sum_sub_distrib,mul_sum]
  exact sum_congr rfl fun _ _=>by ring

theorem shell_slope_diff {A V:Fin k→Vec p} {m:ℝ} (hb:2≤B)
    (he:shellBound A (shellEvent A s) B m)
    (hf:shellBound A (shellEvent A s \ shellEvent A t) B (shellRate k κ U B*(t-s)*m))
    (en:∀j,energy (V j)≤1/κ) (hd:∀i j,|∑l,V i l*A j l|≤1)
    (Δ:Table k) (kp:0<κ) (ht:|t|≤B) (st:s≤t):
    |orthantSlope V t (shellEvent A t) Δ - orthantSlope V s (shellEvent A s) Δ| ≤
    3*shellRate k κ U B*((k:ℝ)^2+k)*(shellCost κ*B^2)*√(total Δ)*m*(t-s):=by
  let E:=shellEvent A s
  let F:=E \ shellEvent A t
  let C:=((k:ℝ)^2+k)*(shellCost κ*B^2)*√(total Δ)
  have c0:0≤C:=by have :=shell_cost_pos kp;unfold C;positivity
  have m0:0≤m:=measureReal_nonneg.trans (shell_zero (by linarith) he)
  have one:=shell_slope hb he V en hd Δ kp (t:=1) (by rw [abs_one];linarith)
  have zero:=shell_slope hb he V en hd Δ kp (t:=0) (by rw [abs_zero];linarith)
  have both:=shell_slope hb hf V en hd Δ kp ht
  have eq:orthantSlope V t F Δ = orthantSlope V t E Δ - orthantSlope V t (shellEvent A t) Δ :=
    integral_diff (shell_meas A t) (slope_int V t Δ E) (shell_sub A st)
  rw [show orthantSlope V t (shellEvent A t) Δ - orthantSlope V s (shellEvent A s) Δ =
       (orthantSlope V t E Δ - orthantSlope V s E Δ) - orthantSlope V t F Δ by
        rw [eq];unfold E;ring,slope_linear]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr st)]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    ((abs_sub ..).trans (add_le_add one zero)) (sub_nonneg.mpr st)) both).trans ?_
  have aux:=le_mul_of_one_le_right (mul_nonneg (mul_nonneg c0 m0) (sub_nonneg.mpr st))
    (shell_ge k kp U hb)
  unfold C at aux
  linarith only [aux]

end OrdinaryWildThreeHalves.EvenFit
