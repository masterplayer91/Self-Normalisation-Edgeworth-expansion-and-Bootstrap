import SelfNormalized.Section838FouTaylor
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ} {z d:ℂ} {g:ℝ→ℂ}
def poly (a b:ℂ) (w:ℝ):= a*((w:ℂ)^2-1)+b*((w:ℂ)^3-1)
theorem iw (wt:weightClass ν B) (j:ℕ) :
    Integrable (fun w:ℝ=>(w:ℂ)^j) (ν:Measure ℝ):=by
  refine (integrable_const (B^j)).mono'
    (show Continuous (fun w:ℝ=>(w:ℂ)^j) by fun_prop).aestronglyMeasurable ?_
  filter_upwards [wt.2.2] with w hw
  rw [norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg w) hw j

theorem mw (ν:ProbabilityMeasure ℝ) (j:ℕ):
    (∫w:ℝ,(w:ℂ)^j ∂(ν:Measure ℝ))=((∫w:ℝ,w^j ∂(ν:Measure ℝ)):ℝ):=by
  simp_rw [←Complex.ofReal_pow,integral_complex_ofReal]

theorem centered_poly (wt:weightClass ν B) (mm:Matches ν) (a b:ℂ):
    Mark ν (poly a b) (polyCost B a b):=by
  refine ⟨by unfold poly;fun_prop,?_,?_⟩
  · filter_upwards [wt.2.2] with w hw
    have aux(j:ℕ):‖(w:ℂ)^j-1‖≤B^j+1:=by
      refine (norm_sub_le ..).trans ?_
      rw [norm_pow,Complex.norm_real,Real.norm_eq_abs,norm_one]
      exact add_le_add (pow_le_pow_left₀ (abs_nonneg _) hw j) le_rfl
    unfold poly polyCost
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (aux 2) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (aux 3) (norm_nonneg _))
  · have i(j:ℕ):Integrable (fun w:ℝ=>(w:ℂ)^j-1) (ν:Measure ℝ):=(iw wt j).sub (integrable_const _)
    unfold poly
    rw [integral_add ((i 2).const_mul _) ((i 3).const_mul _),integral_const_mul,
      integral_const_mul,integral_sub (iw wt 2) (integrable_const _),
      integral_sub (iw wt 3) (integrable_const _),mw,mw]
    unfold Matches at mm
    simp [mm,wt.2.1]

/-- The quadratic response enters with coefficient one. The cubic
response carries the fourth moment of the multiplier. -/
theorem cov_poly (wt:weightClass ν B) (mm:Matches ν) (a b:ℂ):
    cov ν (poly a b)=a+b*((∫w:ℝ,w^4 ∂(ν:Measure ℝ)):ℝ):=by
  have id(w:ℝ):(w:ℂ)*poly a b w=a*((w:ℂ)^3-(w:ℂ)^1)+b*((w:ℂ)^4-(w:ℂ)^1):=by
    unfold poly;ring
  have i(j:ℕ):Integrable (fun w:ℝ=>(w:ℂ)^j-(w:ℂ)^1) (ν:Measure ℝ):=(iw wt j).sub (iw wt 1)
  unfold cov
  simp_rw [id]
  rw [integral_add ((i 3).const_mul _) ((i 4).const_mul _),integral_const_mul,
    integral_const_mul,integral_sub (iw wt 3) (iw wt 1),integral_sub (iw wt 4) (iw wt 1),
    mw,mw,mw]
  unfold Matches at mm
  simp [mm,wt.1]
theorem moved_small (wgt:weightClass ν B) (match3:Matches ν) (mg:Mark ν g v)
    (h:rad B z d v ≤ 1) :
    ‖moved ν z d g - (1+core z d+jet ν z d g)‖ ≤ (exp 1+4)*rad B z d v^4:=by
  have iw (j:ℕ):Integrable (fun w:ℝ=>((w^j:ℝ):ℂ)) (ν:Measure ℝ):=
    (integrable_const (B^j)).mono'
      (show Continuous (fun w:ℝ=>((w^j:ℝ):ℂ)) by fun_prop).aestronglyMeasurable
      (wgt.2.2.mono fun w hw=>by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_pow]
          using pow_le_pow_left₀ (abs_nonneg w) hw j)
  obtain ⟨iq, eq⟩:=mean_quad wgt (core z d)
  let f : ℝ→ℂ:=fun w=>1+((w^2:ℝ):ℂ)*core z d+((w^1:ℝ):ℂ)*z+((w^3:ℝ):ℂ)*skew z d
  have ie:Integrable f (ν:Measure ℝ):=(iq.add ((iw 1).mul_const z)).add ((iw 3).mul_const _)
  have em:(∫ w,f w ∂(ν:Measure ℝ))=1+core z d+skew z d:=by
    unfold f
    erw [integral_add (iq.add ((iw 1).mul_const z)) ((iw 3).mul_const (skew z d)),
      integral_add iq ((iw 1).mul_const z),eq,integral_mul_const,integral_mul_const,
      integral_complex_ofReal,integral_complex_ofReal]
    unfold Matches at match3
    simp [wgt.1,match3]

  let q:=fun w:ℝ=>Complex.exp ((w:ℂ)*z-((w:ℂ)^2*d-g w))
  have qi:Integrable q (ν:Measure ℝ):=by
    refine (integrable_const (exp 2)).mono' ?_ ?_
    · have gm:=mg.meas
      exact (show Measurable q by unfold q;fun_prop).aestronglyMeasurable
    filter_upwards [wgt.2.2,mg.bound] with w hw hg
    let a:=(w:ℂ)*z
    let b:=(w:ℂ)^2*d-g w
    have c:radius a b≤1:=(rad_bound w hw hg z d).trans h
    have c1:‖a‖≤1:=(le_add_of_nonneg_right (sqrt_nonneg _)).trans c
    have c2:‖b‖≤1:=le_trans (le_add_of_nonneg_left (sq_nonneg _))
      ((rsq a b).trans (pow_le_one₀ (rnon _ _) c))
    change ‖Complex.exp (a-b)‖≤_
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr (((Complex.re_le_norm _).trans (norm_sub_le a b)).trans
      (by linarith only [c1,c2]))
  let u:=fun w:ℝ=>(w:ℂ)*g w
  have ui:Integrable u (ν:Measure ℝ):=(integrable_const (B*v)).mono'
    ((Complex.continuous_ofReal.measurable.mul mg.meas).aestronglyMeasurable) (mg.product wgt)
  let F:=fun w:ℝ=>f w+g w+z*u w
  have fi:Integrable F (ν:Measure ℝ):=(ie.add mg.int).add (ui.const_mul _)
  have E:(∫ w,F w ∂(ν:Measure ℝ))=1+core z d+jet ν z d g:=by
    unfold F
    erw [integral_add (show Integrable (fun w=>f w+g w) (ν:Measure ℝ) from ie.add mg.int) (ui.const_mul z),integral_add ie mg.int,em,mg.center,
      integral_const_mul,add_zero,add_assoc (1+core z d)]
    rfl
  change ‖(∫w,q w ∂(ν:Measure ℝ))-_‖≤_
  rw [←E,←integral_sub qi fi]
  refine (norm_integral_le_of_norm_le_const (C:=(exp 1+4)*rad B z d v^4) ?_).trans (by simp)
  filter_upwards [wgt.2.2,mg.bound] with w hw hg
  have sc:=rad_bound w hw hg z d
  have t:=cubic_small (sc.trans h)
  have ce:F w=1+(w:ℂ)*z+core ((w:ℂ)*z) ((w:ℂ)^2*d-g w)+
      skew ((w:ℂ)*z) ((w:ℂ)^2*d-g w):=by
    unfold F f u core skew;push_cast;ring
  change ‖q w-F w‖≤_
  rw [ce]
  exact t.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rnon _ _) sc 4) (by positivity))
theorem moved_relative (wgt:weightClass ν B) (bn:0≤B) (match3:Matches ν)
    (mg:Mark ν g v) (z d:ℂ) {m:ℝ} (hp:‖moved ν z d g‖≤m) (hg:‖G z d‖≤m) :
    ‖moved ν z d g-G z d*(1+jet ν z d g)‖≤m*(price*rad B z d v^4):=by
  let r:=rad B z d v
  have rn:=rnon z d
  have mn:0≤m:=(norm_nonneg _).trans hp
  have h1:(B+1)*radius z d≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
  have rr:radius z d ≤ r:=(le_mul_of_one_le_left rn (by linarith:1≤B+1)).trans h1
  have rp:=rn.trans rr
  have ss:‖jet ν z d g‖≤3*r^3:=by
    refine (jet_bound wgt bn mg z d).trans ?_
    change 3*_ * r^2≤_
    linarith only [mul_le_mul_of_nonneg_right h1 (sq_nonneg r)]
  by_cases h:r≤1
  · have s:=rr.trans h
    have c:=core_le z d
    have u:=c.trans (pow_le_one₀ rn s)
    have lower : 1 ≤ m * exp 1 := by
      rw [G,Complex.norm_exp] at hg
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hg (exp_nonneg _))
      rw [←Real.exp_add]; apply one_le_exp
      linarith [(abs_le.mp ((Complex.abs_re_le_norm _).trans u)).1]
    have lowerK:exp 1+20 ≤ m*price:=by
      simpa only [one_mul,price,mul_assoc] using
        mul_le_mul_of_nonneg_right lower (by positivity:0≤exp 1+20)
    have eg:‖G z d-(1+core z d)‖≤r^4:=by
      rw [G,show Complex.exp (core z d)-(1+core z d) =
         Complex.exp (core z d)-1-core z d by ring]
      refine (Complex.norm_exp_sub_one_sub_id_le u).trans ?_
      exact (pow_le_pow_left₀ (norm_nonneg _) (c.trans
        (pow_le_pow_left₀ rn rr 2)) 2).trans_eq (by ring)
    have eg1:‖G z d-1‖≤2*r^2:=by
      rw [show G z d-1 = G z d-(1+core z d)+core z d by ring]
      refine (norm_add_le ..).trans ?_
      linarith [pow_le_pow_of_le_one rp h (by decide:2≤4),pow_le_pow_left₀ rn rr 2]
    have a:=moved_small wgt match3 mg h
    change ‖moved ν z d g - (1+core z d+jet ν z d g)‖ ≤ (exp 1+4)*r^4 at a
    change ‖moved ν z d g-G z d*(1+jet ν z d g)‖≤m*(price*r^4)
    rw [show moved ν z d g-G z d*(1+jet ν z d g)=
      moved ν z d g-(1+core z d+jet ν z d g)-(G z d-(1+core z d))-
        (G z d-1)*jet ν z d g by ring]
    refine (norm_sub_le ..).trans ((add_le_add_right (norm_sub_le ..) _).trans ?_)
    rw [norm_mul]
    linarith only [a,eg,mul_le_mul eg1 ss (norm_nonneg _) (by positivity),
      mul_le_mul_of_nonneg_right (by linarith only [lowerK]:exp 1+11 ≤ m*price) (pow_nonneg rp 4),
      pow_le_pow_of_le_one rp h (by decide:4≤5)]
  · have hi:=le_of_not_ge h
    have ht:=one_le_pow₀ hi (n:=4)
    have hf:=pow_le_pow_right₀ hi (by decide:3≤4)
    have big:5≤price:=by
      have e1:1≤exp 1:=one_le_exp (by norm_num)
      unfold price;nlinarith
    refine (norm_sub_le ..).trans ((add_le_add_right hp _).trans ?_)
    rw [norm_mul]
    refine (add_le_add_left (mul_le_mul hg (norm_add_le (1:ℂ) _)
      (norm_nonneg _) mn) _).trans ?_
    rw [norm_one];conv_lhs => lhs;rw [←mul_one m]
    rw [←mul_add]
    refine mul_le_mul_of_nonneg_left ?_ mn
    change _≤price*r^4
    linarith only [ss,hf,ht,mul_le_mul_of_nonneg_right big (pow_nonneg rp 4)]
def cost (B:ℝ) (z d:Fin n→ℂ) (v:Vec n):=
  (3*price+18*(∑i,((B+1)*radius (z i) (d i))^2))*
    ∑i,rad B (z i) (d i) (v i)^4

/-- The outer rows can be arbitrary and the shift can have a different
centered multiplier function in every row. No independence between the
shift and the row's numerator is assumed. -/
theorem product_estimate (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (z d:Fin n→ℂ) (g:Fin n→ℝ→ℂ) (v m:Vec n)
    (mg:∀i,Mark ν (g i) (v i))
    (hp:∀i,‖moved ν (z i) (d i) (g i)‖≤m i) (hg:∀i,‖G (z i) (d i)‖≤m i) :
    ‖(∏i,moved ν (z i) (d i) (g i))-Complex.exp (∑i,core (z i) (d i))*
       (1+∑i,jet ν (z i) (d i) (g i))‖≤(∏i,m i)*cost B z d v ∧
    ‖∑i,jet ν (z i) (d i) (g i)‖^2≤cost B z d v:=by
  let r:=fun i=>(B+1)*radius (z i) (d i)
  let t:=fun i=>rad B (z i) (d i) (v i)
  let o:=fun i=>3*r i*t i^2
  let e:=fun i=>price*t i^4
  have cp:=price_pos
  have mn(i):0≤m i:=(norm_nonneg _).trans (hp i)
  have en(i):0≤e i:=by unfold e;positivity
  have jb(i):‖jet ν (z i) (d i) (g i)‖≤o i:=jet_bound wt bn (mg i) _ _
  have h:=Signed.linear_product _ _ _ m e o hp hg en jb
    (fun i=>moved_relative wt bn mm (mg i) _ _ (hp i) (hg i))
  have q:(∑i,o i)^2≤9*(∑i,r i^2)*(∑i,t i^4):=by
    have a:=(Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i=>t i^2))
    simp only [←pow_mul,show 2*2=4 from rfl] at a
    have u:(∑i,o i)=3*∑i,r i*t i^2:=by simp only [o,mul_sum,mul_assoc]
    rw [u,mul_pow]
    linarith only [a]
  have b:3*(∑i,e i)+2*(∑i,o i)^2≤cost B z d v:=by
    change 3*(∑i,price*t i^4)+2*(∑i,o i)^2≤(3*price+18*(∑i,r i^2))*∑i,t i^4
    rw [←mul_sum]
    linarith only [q]
  constructor
  · rw [Complex.exp_sum]
    exact h.trans (mul_le_mul_of_nonneg_left b (prod_nonneg fun i _=>mn i))
  · have a:‖∑i,jet ν (z i) (d i) (g i)‖≤∑i,o i:=(norm_sum_le ..).trans (sum_le_sum fun i _=>jb i)
    refine (pow_le_pow_left₀ (norm_nonneg _) a 2).trans ?_
    linarith only [b,sum_nonneg (s:=univ) (fun i _=>en i),sq_nonneg (∑i,o i)]

theorem cost_quartic (bn:0≤B) (z d:Fin n→ℂ) (v:Vec n) (vn:∀i,0≤v i):
    cost B z d v≤(3*price+18*(∑i,((B+1)*radius (z i) (d i))^2))*
      (8*((∑i,((B+1)*radius (z i) (d i))^4)+∑i,v i^2)):=by
  have :=price_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [←sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _=>?_
  let r:=(B+1)*radius (z i) (d i)
  let y:=√(v i)
  have e:y^2=v i:=Real.sq_sqrt (vn i)
  change (r+y)^4≤8*(r^4+v i^2)
  rw [←e]
  have a:(r+y)^2≤2*(r^2+y^2):=by nlinarith [sq_nonneg (r-y)]
  nlinarith only [pow_le_pow_left₀ (sq_nonneg _) a 2,sq_nonneg (r^2-y^2)]
#print axioms product_estimate

end EvenFit.One.Refit
end OrdinaryWildThreeHalves
