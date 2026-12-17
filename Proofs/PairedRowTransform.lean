import AdaptiveRow
import GaussianCubeLevel
open MeasureTheory Real Complex
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube

def cubicJet (U V:ℂ):ℂ:=1+(V+U^2/2)+(U+U*V+U^3/6)
def rowRemainder (B H K:ℝ):ℝ:=(K*(1+B))^4*Real.exp H/24 + K^2/2+K^3/2+K^3*B/2+K^3*B^2/6

theorem paired_jet_remainder {U V:ℂ}{t K B H:ℝ}
    (tp:0≤t)(kt:0≤K)(tb:t≤B)(hp:0≤H)(re:(U+V).re≤H)
    (ub:‖U‖≤K*t)(vb:‖V‖≤K*t^2):
    ‖Complex.exp (U+V)-cubicJet U V‖≤rowRemainder B H K*t^4:=by
  have bp:0≤B:=tp.trans tb
  have r:‖U+V‖≤(K*(1+B))*t:=by apply (norm_add_le ..).trans; nlinarith only [ub,vb,mul_le_mul_of_nonneg_left tb (mul_nonneg kt tp)]
  have h:=AuditRevision.complex_fourth_remainder (U+V)
  have ht:‖Complex.exp (U+V)-(1+(U+V)+(U+V)^2/2+(U+V)^3/6)‖≤(K*(1+B))^4*Real.exp H/24*t^4:=by
    apply h.trans
    have m:=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) r 4)
      (Real.exp_le_exp.mpr (max_le re hp)) (Real.exp_pos _).le (by positivity)
    exact (div_le_div_of_nonneg_right m (by norm_num : (0:ℝ)≤24)).trans_eq (by ring)
  let a:=V^2/2;let b:= U^2*V/2;let c:= U*V^2/2;let d:=V^3/6
  have id:(1+(U+V)+(U+V)^2/2+(U+V)^3/6)-cubicJet U V=a+b+c+d:=by dsimp [a,b,c,d,cubicJet];ring
  have A:‖a‖≤ K^2/2*t^4:=by
    dsimp [a];rw [norm_div,norm_pow];norm_num
    exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) vb 2) (by norm_num :(0:ℝ)≤2)).trans_eq (by ring)
  have B':‖b‖≤K^3/2*t^4:=by
    dsimp [b];rw [norm_div,norm_mul,norm_pow];norm_num
    have v:=mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ub 2) vb (norm_nonneg _) (by positivity)
    exact (div_le_div_of_nonneg_right v (by norm_num :(0:ℝ)≤2)).trans_eq (by ring)
  have C':‖c‖≤K^3*B/2*t^4:=by
    dsimp [c];rw [norm_div,norm_mul,norm_pow];norm_num
    have v:=mul_le_mul ub (pow_le_pow_left₀ (norm_nonneg _) vb 2) (sq_nonneg _) (by positivity)
    have w:=mul_le_mul_of_nonneg_left tb (by positivity :0≤K^3*t^4)
    nlinarith only [v,w]
  have D':‖d‖≤K^3*B^2/6*t^4:=by
    dsimp [d];rw [norm_div,norm_pow];norm_num
    have v:=pow_le_pow_left₀ (norm_nonneg _) vb 3
    have w:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp tb 2) (by positivity :0≤K^3*t^4)
    nlinarith only [v,w]
  have er:= (norm_add_le (a+b+c) d).trans (add_le_add ((norm_add_le (a+b) c).trans
    (add_le_add ((norm_add_le a b).trans (add_le_add A B')) C')) D')
  have line:=norm_sub_le_norm_sub_add_norm_sub (Complex.exp (U+V)) (1+(U+V)+(U+V)^2/2+(U+V)^3/6) (cubicJet U V)
  rw [id] at line
  exact line.trans ((add_le_add ht er).trans_eq (by dsimp [rowRemainder];ring))

theorem paired_population_jet {Ω} [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (U V:Ω→ℂ)(t:Ω→ℝ)(um:Measurable U)(vm:Measurable V)(ti:Integrable (fun x=>t x^4) μ)
    {K B H:ℝ}(kp:0≤K)(hp:0≤H)(tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B)
    (ub:∀ᵐx ∂μ,‖U x‖≤K*t x)(vb:∀ᵐx ∂μ,‖V x‖≤K*(t x)^2)
    (re:∀ᵐx ∂μ,(U x+V x).re≤H ∧ (-U x+V x).re≤H) :
    let m:=fun (sg:ℝ)=>∫x,Complex.exp ((sg:ℂ)*U x+V x) ∂μ
    let b:=∫x,V x+(U x)^2/2 ∂μ
    let k:=∫x,U x+U x*V x+(U x)^3/6 ∂μ
    ∀sg:ℝ,sg=1 ∨ sg= -1 →
    ‖m sg-(1+b+(sg:ℂ)*k)‖≤rowRemainder B H K*(∫x,t x^4 ∂μ):=by
  intro m b k sg sign
  let S:=fun x=>(sg:ℂ)*U x
  have obs:|(sg:ℝ)|=1:=by rcases sign with h|h <;> rw [h] <;> norm_num
  have cs:‖(sg:ℂ)‖=1:=by simpa using obs
  have sn:∀ᵐx ∂μ,‖S x‖≤K*t x:=by filter_upwards [ub] with x hx; change ‖(sg:ℂ)*U x‖≤_; rw [norm_mul,cs,one_mul]; exact hx
  have hreal:∀ᵐx ∂μ,(S x+V x).re≤H:=by
    filter_upwards [re] with x hx
    rcases sign with h|h
    · simpa only [S,h,Complex.ofReal_one,one_mul] using hx.1
    · simpa only [S,h,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul] using hx.2
  have ibnd:∀ᵐx ∂μ,‖U x‖≤K*B:=by filter_upwards [tp,tb,ub] with x tx bx ux;exact ux.trans (mul_le_mul_of_nonneg_left bx kp)
  have jbnd:∀ᵐx ∂μ,‖V x‖≤K*B^2:=by filter_upwards [tp,tb,vb] with x tx bx vx;exact vx.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tx bx 2) kp)
  have ub2(j:ℕ): Integrable (fun x=>U x^j) μ:= (integrable_const (μ:=μ) ((K*B)^j)).mono' (um.pow_const j).aestronglyMeasurable
    (by filter_upwards [ibnd] with x hx;rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) hx j)
  have iu:Integrable U μ:=by simpa using ub2 1
  have iv:= (integrable_const (μ:=μ) (K*B^2)).mono' vm.aestronglyMeasurable jbnd
  have iuv:Integrable (fun x=>U x*V x) μ:= (integrable_const (μ:=μ) (K*B*(K*B^2))).mono' (um.mul vm).aestronglyMeasurable
    (by filter_upwards [ibnd,jbnd] with x hx hy;rw [norm_mul];exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))
  have ib:Integrable (fun x=>V x+(U x)^2/2) μ:=iv.add ((ub2 2).div_const _)
  have ik:Integrable (fun x=>U x+U x*V x+U x^3/6) μ:=(iu.add iuv).add ((ub2 3).div_const _)
  have eq(x):cubicJet (S x) (V x)=1+(V x+(U x)^2/2)+(sg:ℂ)*(U x+U x*V x+U x^3/6):=by
    rcases sign with h|h <;> simp [S,cubicJet,h] <;> ring
  have prop:(∫x,cubicJet (S x) (V x) ∂μ)=1+b+(sg:ℂ)*k:=by
    simp_rw [eq]
    have mm: Integrable (fun x => 1+(V x+U x^2/2)) μ:=(integrable_const (μ:=μ) (1:ℂ)).add ib
    rw [integral_add mm (ik.const_mul (sg:ℂ)),integral_add (integrable_const _) ib,integral_const_mul]
    simp [b,k]
  have ie:Integrable (fun x=>Complex.exp (S x+V x)) μ:=(integrable_const (μ:=μ) (Real.exp H)).mono'
    (((measurable_const.mul um).add vm).cexp.aestronglyMeasurable) (by filter_upwards [hreal] with x hx;exact (Complex.norm_exp _).trans_le (Real.exp_le_exp.mpr hx))
  have ic:Integrable (fun x=>cubicJet (S x) (V x)) μ:=by simp_rw [eq];exact ((integrable_const (μ:=μ) (1:ℂ)).add ib).add (ik.const_mul _)
  rw [←prop]
  change ‖(∫x,Complex.exp (S x+V x) ∂μ)-(∫x,cubicJet (S x) (V x) ∂μ)‖≤_
  rw [←integral_sub ie ic,←integral_const_mul]
  apply norm_integral_le_of_norm_le (ti.const_mul _)
  filter_upwards [tp,tb,sn,vb,hreal] with x tx bx ux vx hx
  exact paired_jet_remainder tx kp bx hp hx ux vx

end SelfNormalized.EmpiricalCube
