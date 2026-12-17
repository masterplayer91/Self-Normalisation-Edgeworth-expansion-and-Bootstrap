import SelfNormalized.Section821OneHerm

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

theorem scaled_energy (v:Vec p) {r:ℝ} (ln:0≤L) (h:energy v≤r^2*L):
    ∃u:Vec p,energy u≤L ∧ v=fun i=>r*u i:=by
  by_cases z:r=0
  · refine ⟨0,by simpa [energy] using ln,?_⟩
    funext i
    have e:v i ^2≤energy v:=single_le_sum (f:=fun j=>v j^2) (fun _ _=>sq_nonneg _) (mem_univ i)
    subst r; simp at h ⊢
    nlinarith
  refine ⟨fun i=>v i/r,?_,funext fun i=>(mul_div_cancel₀ (v i) z).symm⟩
  simp only [energy,div_pow,←sum_div]
  rw [div_le_iff₀ (sq_pos_of_ne_zero z),mul_comm]
  exact h

def hermCost (q b L:ℝ):=8*b^3+432+3*L*(1+(4*b^2+32))+q*(2*(4*b^2+32)+L)
theorem row_bound (V:Fin k→Vec p) (kp:0<κ) (en:∀j,energy (V j)≤1/κ)
    (u:Vec k) (t:ℝ) (hq:1≤q) (tq:|t|≤q) (hb:0≤b)
    (E:Set (Vec p)) (hp:0<(fitStd p).real E)
    (he:q^2*(1/κ)/2-q*b≤log ((fitStd p).real E)):
    |∫w in E,rowSkew V t u w ∂fitStd p| ≤
    hermCost q b (1/κ) * (fitStd p).real E * (((1+k)*size u)^3):=by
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
  have sq(v:Vec p)(h:energy v≤1/κ):= mask_sq_mean v hq hb E hp
    (le_trans (by gcongr) he)
  have quad:|∫w in E,fitQuadratic a y w ∂fitStd p| ≤(2*(4*b^2+32)+1/κ)*(fitStd p).real E:=by
    have i(v:Vec p):=(fit_linear_l2 v).intg.integrableOn (s:=E)
    have c:IntegrableOn (fun _:Vec p=>1/κ) E (fitStd p):=integrable_const _
    have h:=integral_mono (μ:=(fitStd p).restrict E)
      (((fit_quadratic_l2 a y).mem.integrable (by norm_num)).abs.integrableOn)
      (((i a).add (i y)).add c) (fun w=>mask_quad_abs ea ey w)
    erw [integral_add ((i a).add (i y)) c,integral_add (i a) (i y),setIntegral_const,smul_eq_mul] at h
    refine abs_integral_le_integral_abs.trans ?_
    linarith only [h,sq a ea,sq y ey]
  simp_rw [eq]
  rw [integral_add (((fit_cubic_mem a a a).integrable (by norm_num)).const_mul _).integrableOn
    (((fit_quadratic_mem a y).integrable (by norm_num)).const_mul _).integrableOn,
    integral_const_mul,integral_const_mul]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity : 0≤1/6*r^3),abs_mul,neg_mul,abs_neg,
    abs_of_nonneg (mul_nonneg rn dn)]
  have c:=cubic_mean a hq hb E hp ea he
  refine (add_le_add (mul_le_mul (show 1/6*r^3 ≤ r^3 by linarith only [pow_nonneg rn 3])
    c (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left quad (by positivity))).trans_eq ?_
  unfold hermCost d r;ring

end OrdinaryWildThreeHalves.EvenFit.One
