import SelfNormalized.Section838Moments
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
def size (x:Vec k) := √(OrdinaryWildThreeHalves.energy x)
theorem cubic_mean (v:Vec p) (hq:1≤q) (hb:0≤b)
    (E:Set (Vec p)) {μ : ℝ} (hp : 0 < μ) (hm : (fitStd p).real E ≤ μ) (en:OrdinaryWildThreeHalves.energy v≤L)
    (he:q^2*L/2-q*b≤log μ):
    |∫w in E,fitCubic v v v w ∂fitStd p| ≤
    (8*b^3+432+3*L*(1+(4*b^2+32)))*μ:=by
  have ee:q^2*OrdinaryWildThreeHalves.energy v/2-q*b≤log μ:=(by gcongr : _ ≤ q^2*L/2-q*b).trans he
  have aux (r:ℝ) (sq:r^2=q^2):
      (∫w in E,exp (r*fitLinear v w-q*b) ∂fitStd p)≤μ:=by
    obtain ⟨ii,eh⟩:=mask_mgf v r (q*b)
    refine (setIntegral_le_integral ii (Eventually.of_forall (fun _=>exp_nonneg _))).trans ?_
    rw [eh,sq]
    exact (exp_le_exp.mpr ee).trans_eq (exp_log hp)
  have ip:=(mask_mgf v q (q*b)).1.integrableOn (s:=E)
  have im:=(mask_mgf v (-q) (q*b)).1.integrableOn (s:=E)
  have i0:IntegrableOn (fun _:Vec p=>8*b^3) E (fitStd p):=integrable_const _
  have i1:IntegrableOn (fun _:Vec p=>(1:ℝ)) E (fitStd p):=integrable_const _
  have i2:=(linear_sq v).integrableOn (s:=E)
  have nn:=e_non v
  have a(w:Vec p): |fitCubic v v v w|≤8*b^3+216*(exp (q*fitLinear v w-q*b)+exp (-q*fitLinear v w-q*b))+
      3*L*(1+fitLinear v w^2):=by
    rw [cubic_real]
    refine (abs_sub ..).trans (add_le_add (by rw [abs_pow];exact cube_point hq hb _) ?_)
    rw [abs_mul,abs_of_nonneg (by positivity:0≤3*OrdinaryWildThreeHalves.energy v)]
    exact mul_le_mul (by gcongr) (abs_le.mpr ⟨by nlinarith [sq_nonneg (fitLinear v w+1/2)],
      by nlinarith [sq_nonneg (fitLinear v w-1/2)]⟩) (abs_nonneg _) (by linarith)
  have w:=integral_mono (μ:=(fitStd p).restrict E)
    (((fit_cubic_mem v v v).integrable (by norm_num)).abs.integrableOn)
    ((i0.add ((ip.add im).const_mul 216)).add ((i1.add i2).const_mul (3*L))) a
  erw [integral_add (i0.add ((ip.add im).const_mul 216)) ((i1.add i2).const_mul (3*L)),
    integral_add i0 ((ip.add im).const_mul 216),setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_add ip im,integral_const_mul, integral_add i1 i2,setIntegral_const,smul_eq_mul] at w
  refine abs_integral_le_integral_abs.trans ?_
  linarith only [aux q rfl,aux (-q) (neg_sq _),w,
    mul_le_mul_of_nonneg_right hm (pow_nonneg hb 3),
    mul_le_mul_of_nonneg_right hm (nn.trans en),
    mul_le_mul_of_nonneg_left (mask_sq_mean v hq hb E hp hm ee) (nn.trans en)]
theorem scaled_energy (v:Vec p) {r:ℝ} (ln:0≤L) (h:OrdinaryWildThreeHalves.energy v≤r^2*L):
    ∃u:Vec p,OrdinaryWildThreeHalves.energy u≤L ∧ v=fun i=>r*u i:=by
  by_cases z:r=0
  · refine ⟨0,by simpa [OrdinaryWildThreeHalves.energy] using ln,?_⟩
    funext i
    have e:v i ^2≤OrdinaryWildThreeHalves.energy v:=single_le_sum (f:=fun j=>v j^2) (fun _ _=>sq_nonneg _) (mem_univ i)
    subst r; simp at h ⊢
    nlinarith
  refine ⟨fun i=>v i/r,?_,funext fun i=>(mul_div_cancel₀ (v i) z).symm⟩
  simp only [OrdinaryWildThreeHalves.energy,div_pow,←sum_div]
  rw [div_le_iff₀ (sq_pos_of_ne_zero z),mul_comm]
  exact h

def hermCost (q b L:ℝ):=8*b^3+432+3*L*(1+(4*b^2+32))+q*(2*(4*b^2+32)+L)
theorem row_bound (V:Fin k→Vec p) (kp:0<κ) (en:∀j,OrdinaryWildThreeHalves.energy (V j)≤1/κ)
    (u:Vec k) (t:ℝ) (hq:1≤q) (tq:|t|≤q) (hb:0≤b)
    (E:Set (Vec p)) {μ : ℝ} (hp : 0 < μ) (hm : (fitStd p).real E ≤ μ)
    (he:q^2*(1/κ)/2-q*b≤log μ):
    |∫w in E,rowSkew V t u w ∂fitStd p| ≤
    hermCost q b (1/κ) * μ * (((1+k)*size u)^3):=by
  let r:=(1+k)*size u
  let d:=q*r^2
  have sn:0≤size u:=sqrt_nonneg _
  have rn:0≤r:=by unfold r;positivity
  have qn:=zero_le_one.trans hq
  have dn:0≤d:=by unfold d;positivity
  have hu(i:Fin k): |u i|≤size u:=by
    rw [←sqrt_sq_eq_abs]
    exact sqrt_le_sqrt (single_le_sum (f:=fun j=>u j^2) (fun _ _=>sq_nonneg _) (mem_univ i))
  have ha:=direction_energy en kp u hu sn (show (k:ℝ)*size u≤r by unfold r;linarith)
  have hu'(i:Fin k): |squareDir t u i|≤q*size u^2:=by
    rw [squareDir,abs_mul,abs_div,abs_pow,abs_of_pos (by norm_num:(0:ℝ)<2)]
    exact mul_le_mul (by linarith : |t|/2≤q) (pow_le_pow_left₀ (abs_nonneg _) (hu i) 2)
      (by positivity) qn
  have hd:(k:ℝ)*(q*size u^2)≤d:=by
    unfold d r
    exact (mul_le_mul_of_nonneg_right (show (k:ℝ)≤(1+k)^2 by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
      (show 0≤q*size u^2 by positivity)).trans_eq (by ring)
  have hb' :=direction_energy en kp (squareDir t u) hu' (by positivity) hd
  obtain ⟨a,ea,va⟩:=scaled_energy _ (by positivity) ha
  obtain ⟨y,ey,vy⟩:=scaled_energy _ (by positivity) hb'
  have eq(w:Vec p): rowSkew V t u w =
      (1/6*r^3)*fitCubic a a a w+(-r*d)*fitQuadratic a y w:=by
    simp only [rowSkew,va,vy,fitCubic,fitQuadratic,mul_sum]
    congr 1
    · exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>sum_congr rfl fun l _=>by ring
    · exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
  have sq(v:Vec p)(h:OrdinaryWildThreeHalves.energy v≤1/κ):= mask_sq_mean v hq hb E hp hm
    (le_trans (by gcongr) he)
  have quad:|∫w in E,fitQuadratic a y w ∂fitStd p| ≤(2*(4*b^2+32)+1/κ)*μ:=by
    have i(v:Vec p):=(linear_sq v).integrableOn (s:=E)
    have c:IntegrableOn (fun _:Vec p=>1/κ) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      (((fit_quadratic_mem a y).integrable (by norm_num)).abs.integrableOn)
      (((i a).add (i y)).add c) (fun w=>mask_quad_abs ea ey w)
    erw [integral_add ((i a).add (i y)) c,integral_add (i a) (i y),setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    linarith only [h,sq a ea,sq y ey,mul_le_mul_of_nonneg_right hm (by positivity : 0≤1/κ)]
  simp_rw [eq]
  rw [integral_add (((fit_cubic_mem a a a).integrable (by norm_num)).const_mul _).integrableOn
    (((fit_quadratic_mem a y).integrable (by norm_num)).const_mul _).integrableOn,
    integral_const_mul,integral_const_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/6*r^3),abs_mul,neg_mul,abs_neg,
    abs_of_nonneg (mul_nonneg rn dn)]
  have c:=cubic_mean a hq hb E hp hm ea he
  refine (add_le_add (mul_le_mul (show 1/6*r^3 ≤ r^3 by linarith only [pow_nonneg rn 3])
    c (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left quad (by positivity))).trans_eq ?_
  unfold hermCost d r;ring

open EvenFit.One.Trilinear (unit tensor)
theorem coeff_bound {f:Vec k→ℝ} {R:ℝ} (h:∀u:Vec k,(∀i,|u i|≤3)→ |f u|≤R)
    (a b c:Fin k): |EvenFit.One.Trilinear.coeff f a b c|≤R:=by
  have e(i j:Fin k):|unit i j|≤1:=by unfold unit;split<;>norm_num
  have q:=h (unit a+unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have r:=h (unit a+unit b-unit c) (fun i=>(abs_sub ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have s:=h (unit a-unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_sub ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have l:=h (-unit a+unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add ((abs_neg _).le.trans (e a i))
      (e b i))) (e c i)).trans (by norm_num)))
  unfold EvenFit.One.Trilinear.coeff
  apply abs_le.mpr
  constructor<;>linarith only [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp r).1,(abs_le.mp r).2,
    (abs_le.mp s).1,(abs_le.mp s).2,(abs_le.mp l).1,(abs_le.mp l).2]
theorem small_size (u:Vec k) (hu:∀i,|u i|≤3):
    size u≤3*(1+(k:ℝ)):=by
  have h(i):u i^2≤(3:ℝ)^2:=sq_le_sq.mpr ((hu i).trans (le_abs_self _))
  have e:=sum_le_sum (s:=univ) fun i _=>h i
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  exact sqrt_le_iff.mpr ⟨by positivity,e.trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])⟩

#print axioms row_bound
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
