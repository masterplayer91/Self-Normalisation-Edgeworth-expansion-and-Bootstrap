import SelfNormalized.Section838FouRelative
/- The signed transform comparison from Theorem43SingleEven, §819 and §830.
Included proofs have been reduced to the row and product estimates used here. -/
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ} {z d:ℂ} {g:ℝ→ℂ}
def radius (z d : ℂ) : ℝ := ‖z‖ + √‖d‖
def core (z d : ℂ) : ℂ := z^2/2-d
def G (z d : ℂ) : ℂ := Complex.exp (core z d)

theorem rnon (z d : ℂ) : 0 ≤ radius z d := by unfold radius; positivity

theorem rsq (z d : ℂ) : ‖z‖^2 + ‖d‖ ≤ radius z d ^ 2 := by
  unfold radius
  nlinarith [Real.sq_sqrt (norm_nonneg d), mul_nonneg (norm_nonneg z) (Real.sqrt_nonneg ‖d‖)]

theorem core_le (z d : ℂ) : ‖core z d‖ ≤ radius z d ^ 2 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,norm_pow];norm_num
  nlinarith [rsq z d]

theorem small_cubic {z d:ℂ} (h:radius z d ≤ 1) :
    ‖Complex.exp (z-d)-(1+(z-d)+(z-d)^2/2+(z-d)^3/6)‖ ≤
    exp 1 * radius z d ^ 4 := by
  have ds:‖d‖≤√‖d‖:=by
    have a:√‖d‖≤1:= (le_add_of_nonneg_left (norm_nonneg z)).trans h
    nlinarith [Real.sq_sqrt (norm_nonneg d),Real.sqrt_nonneg ‖d‖]
  have sm:‖z-d‖≤radius z d:=(norm_sub_le ..).trans (add_le_add_left ds _)
  have t:=Complex.norm_exp_sub_sum_le_norm_mul_exp (z-d) 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at t
  refine t.trans ?_
  rw [mul_comm]
  exact mul_le_mul (exp_le_exp.mpr (sm.trans h))
    (pow_le_pow_left₀ (norm_nonneg _) sm _) (by positivity) (exp_nonneg _)

theorem scaled (b:ℝ) (bw:|b| ≤ B) (z d:ℂ) :
    radius ((b:ℂ)*z) ((b:ℂ)^2*d) ≤ B*radius z d := by
  unfold radius
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _),←mul_add]
  exact mul_le_mul_of_nonneg_right bw (rnon _ _)

theorem mean_quad (wgt:weightClass ν B) (c:ℂ) :
    Integrable (fun w:ℝ=>1+((w^2:ℝ):ℂ)*c) (ν:Measure ℝ) ∧
    (∫w:ℝ,1+((w^2:ℝ):ℂ)*c ∂(ν:Measure ℝ))=1+c := by
  have iw:Integrable (fun w:ℝ=>((w^2:ℝ):ℂ)) (ν:Measure ℝ):=
    (integrable_const (B^2)).mono'
      (show Continuous (fun w:ℝ=>((w^2:ℝ):ℂ)) by fun_prop).aestronglyMeasurable
      (wgt.2.2.mono fun w hw=>by
        simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg w),sq_abs]
          using pow_le_pow_left₀ (abs_nonneg w) hw 2)
  refine ⟨(integrable_const _).add (iw.mul_const _),?_⟩
  rw [integral_add (integrable_const _) (iw.mul_const _),integral_mul_const,
    integral_complex_ofReal]
  simp [wgt.2.1]


namespace One
def Matches (ν : ProbabilityMeasure ℝ) := (∫ w : ℝ, w^3 ∂(ν:Measure ℝ)) = 1
def skew (z d:ℂ) : ℂ := z^3/6 - z*d
theorem skew_le (z d:ℂ) : ‖skew z d‖ ≤ 2*radius z d^3 :=by
  have aux:‖z‖≤radius z d:=le_add_of_nonneg_right (sqrt_nonneg _)
  have h:‖d‖≤radius z d^2:=by linarith [rsq z d,sq_nonneg ‖z‖]
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,norm_mul,norm_pow];norm_num
  linarith only [pow_le_pow_left₀ (norm_nonneg z) aux 3,
    mul_le_mul aux h (norm_nonneg _) (rnon z d),pow_nonneg (rnon z d) 3]

theorem cubic_small {z d:ℂ} (h:radius z d ≤ 1):
    ‖Complex.exp (z-d)-(1+z+core z d+skew z d)‖ ≤ (exp 1 + 4)*radius z d^4:=by
  let r:=radius z d
  have rn:=rnon z d
  have dn:‖d‖≤r^2:=by linarith [rsq z d,sq_nonneg ‖z‖]
  have zn:‖z‖≤r:=le_add_of_nonneg_right (sqrt_nonneg _)
  have d1:‖d‖≤1:=dn.trans (pow_le_one₀ rn h)
  have d2:‖d‖^2≤r^4:=by simpa [←pow_mul] using pow_le_pow_left₀ (norm_nonneg _) dn 2
  have d3:‖d‖^3≤r^4:=(pow_le_pow_of_le_one (norm_nonneg _) d1 (by decide:2≤3)).trans d2
  have zd:‖z‖^2*‖d‖≤r^4:=by
    have a:‖z‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) zn _
    exact (mul_le_mul a dn (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have z2:‖z‖*‖d‖^2≤r^4:=(mul_le_of_le_one_left (sq_nonneg _) (zn.trans h)).trans d2
  have rem:‖d^2/2-z^2*d/2+z*d^2/2-d^3/6‖≤4*r^4:=by
    refine (norm_sub_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans
      ((add_le_add_right (add_le_add_right (norm_sub_le ..) _) _).trans ?_))
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_ofNat]
    linarith only [d2,d3,zd,z2,pow_nonneg rn 4]
  rw [show Complex.exp (z-d)-(1+z+core z d+skew z d)=
       Complex.exp (z-d)-(1+(z-d)+(z-d)^2/2+(z-d)^3/6)+(d^2/2-z^2*d/2+z*d^2/2-d^3/6)
       by unfold core skew;ring]
  exact (norm_add_le ..).trans ((add_le_add (small_cubic h) rem).trans_eq (by unfold r;ring))

theorem product_core {ι:Type*} (S:Finset ι) (u g s:ι→ℂ) (m e o:ι→ℝ)
    (pu:∀i,‖u i‖≤m i) (pg:∀i,‖g i‖≤m i)
    (he:∀i,‖u i-g i*(1+s i)‖≤m i*e i)
    (ho:∀i,‖u i-g i‖≤m i*(2*o i)) (hs:∀i,‖s i‖≤o i) :
    ‖(∏ i ∈ S,u i) - (∏ i ∈ S,g i)*(1+∑ i ∈ S,s i)‖≤
       (∏ i ∈ S,m i)*((∑ i ∈ S,e i)+(∑ i ∈ S,o i)^2) := by
  classical
  have mn (i):0≤m i:=(norm_nonneg _).trans (pu i)
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i T h ih =>
    let U:=∏ j ∈ T,u j
    let A:=∏ j ∈ T,g j
    let M:=∏ j ∈ T,m j
    let H:=∑ j ∈ T,s j
    let E:=∑ j ∈ T,e j
    let O:=∑ j ∈ T,o j
    have M0:0≤M:=prod_nonneg fun j _=>mn j
    have hb:‖H‖≤O:=(norm_sum_le ..).trans (sum_le_sum fun j _=>hs j)
    have ha:‖A‖≤M:=by
      unfold A;rw [norm_prod]; exact prod_le_prod (fun _ _=>norm_nonneg _) (fun j _=>pg j)
    have j2:‖U-A*(1+H)‖≤M*(E+O^2):=ih
    simp only [prod_insert h,sum_insert h]
    change ‖u i*U - g i*A*(1+(s i+H))‖ ≤ m i*M*(e i+E+(o i+O)^2)
    rw [show u i*U - g i*A*(1+(s i+H)) =
      (u i-g i*(1+s i))*A+u i*(U-A*(1+H))+
      (u i-g i)*(A*H) by ring]
    refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
    simp only [norm_mul]
    have en:0≤m i*e i:=(norm_nonneg _).trans (he i)
    have on:0≤m i*(2*o i):=(norm_nonneg _).trans (ho i)
    refine (add_le_add (add_le_add (mul_le_mul (he i) ha (norm_nonneg _) en)
      (mul_le_mul (pu i) j2 (norm_nonneg _) (mn i)))
      (mul_le_mul (ho i) (mul_le_mul ha hb (norm_nonneg _) M0)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) on)).trans ?_
    linarith only [mul_nonneg (mul_nonneg (mn i) M0) (sq_nonneg (o i))]


end One
namespace Signed
/-- A product estimate allowing errors charged in L¹ and leading terms charged in L². -/
theorem linear_product {ι:Type*} [Fintype ι] (f g j:ι→ℂ) (m d t:ι→ℝ)
    (hf:∀i,‖f i‖≤m i) (hg:∀i,‖g i‖≤m i)
    (hd:∀i,0≤d i) (hj:∀i,‖j i‖≤t i)
    (he:∀i,‖f i-g i*(1+j i)‖≤m i*d i) :
    ‖(∏i,f i)-(∏i,g i)*(1+∑i,j i)‖ ≤
      (∏i,m i)*(3*(∑i,d i)+2*(∑i,t i)^2):=by
  have mn(i):0≤m i:=(norm_nonneg _).trans (hf i)
  have tn(i):0≤t i:=(norm_nonneg _).trans (hj i)
  have mp:0≤∏i,m i:=prod_nonneg fun i _=>mn i
  rcases le_total (∑i,d i) 1 with small|big
  · have h(i):‖f i-g i‖≤m i*(2*(d i+t i)):=by
      rw [show f i-g i=f i-g i*(1+j i)+g i*j i by ring]
      refine (norm_add_le ..).trans ?_
      rw [norm_mul]
      refine (add_le_add (he i) (mul_le_mul (hg i) (hj i) (norm_nonneg _) (mn i))).trans ?_
      rw [←mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [tn i,hd i]) (mn i)
    have p:=One.product_core univ f g j m d (fun i=>d i+t i) hf hg he h
      (fun i=>(hj i).trans (le_add_of_nonneg_left (hd i)))
    rw [sum_add_distrib] at p
    refine p.trans (mul_le_mul_of_nonneg_left ?_ mp)
    have dn:0≤∑i,d i:=sum_nonneg fun i _=>hd i
    nlinarith only [mul_le_mul_of_nonneg_left small dn,sq_nonneg ((∑i,d i)-(∑i,t i))]
  · have b:‖1+∑i,j i‖ ≤ 1+∑i,t i:=by
      simpa only [norm_one] using (norm_add_le (1:ℂ) (∑i,j i)).trans
        (add_le_add le_rfl ((norm_sum_le ..).trans (sum_le_sum fun i _=>hj i)))
    refine (norm_sub_le ..).trans ?_
    rw [norm_mul,norm_prod,norm_prod]
    refine (add_le_add (prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>hf i))
      (mul_le_mul (prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>hg i)) b
        (norm_nonneg _) mp)).trans ?_
    conv_lhs => lhs;rw [←mul_one (∏i,m i)]
    rw [←mul_add]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [big,sq_nonneg ((∑i,t i)-1/2)]) mp


end Signed
namespace One.Refit
structure Mark (ν:ProbabilityMeasure ℝ) (g:ℝ→ℂ) (v:ℝ) : Prop where
  meas:Measurable g
  bound:∀ᵐ w ∂(ν:Measure ℝ), ‖g w‖≤v
  center:(∫w,g w ∂(ν:Measure ℝ))=0

def cov (ν:ProbabilityMeasure ℝ) (g:ℝ→ℂ) := ∫w,(w:ℂ)*g w ∂(ν:Measure ℝ)
def moved (ν:ProbabilityMeasure ℝ) (z d:ℂ) (g:ℝ→ℂ) :=
  ∫ w,Complex.exp ((w:ℂ)*z-((w:ℂ)^2*d-g w)) ∂(ν:Measure ℝ)
def jet (ν:ProbabilityMeasure ℝ) (z d:ℂ) (g:ℝ→ℂ) := skew z d+z*cov ν g
def rad (B:ℝ) (z d:ℂ) (v:ℝ) := (B+1)*radius z d+√v

theorem Mark.nn (h:Mark ν g v):0≤v:=by
  obtain ⟨w,hw⟩:=h.bound.exists
  exact (norm_nonneg _).trans hw

theorem Mark.int (h:Mark ν g v):Integrable g (ν:Measure ℝ):=
  (integrable_const v).mono' h.meas.aestronglyMeasurable h.bound

theorem Mark.product (h:Mark ν g v) (wt:weightClass ν B):
    ∀ᵐ w : ℝ ∂(ν:Measure ℝ),‖(w:ℂ)*g w‖≤B*v:=by
  filter_upwards [wt.2.2,h.bound] with w hw hg
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul hw hg (norm_nonneg _) ((abs_nonneg _).trans hw)

theorem Mark.cov_le (h:Mark ν g v) (wt:weightClass ν B):‖cov ν g‖≤B*v:=by
  exact (norm_integral_le_of_norm_le_const (h.product wt)).trans (by simp)

theorem rad_bound (w:ℝ) (hw:|w|≤B) (h:‖g w‖≤v) (z d:ℂ) :
    radius ((w:ℂ)*z) ((w:ℂ)^2*d-g w) ≤ rad B z d v:=by
  have a:=scaled w hw z d
  have r:=rnon z d
  let b:=(w:ℂ)^2*d
  have y:√‖b-g w‖≤√‖b‖+√v:=by
    refine (Real.sqrt_le_sqrt ((norm_sub_le ..).trans (add_le_add le_rfl h))).trans ?_
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [Real.sq_sqrt (norm_nonneg b),Real.sq_sqrt ((norm_nonneg _).trans h),mul_nonneg (sqrt_nonneg ‖b‖) (sqrt_nonneg v)]⟩
  unfold rad
  change ‖(w:ℂ)*z‖+√‖b-g w‖≤_
  change ‖(w:ℂ)*z‖+√‖b‖≤_ at a
  linarith only [a,r,y]

/-- The first correction has a factor of the original linear radius,
so no sum of square roots of the perturbations is needed. -/
theorem jet_bound (wt:weightClass ν B) (bn:0≤B) (h:Mark ν g v) (z d:ℂ):
    ‖jet ν z d g‖≤3*((B+1)*radius z d)*rad B z d v^2:=by
  let r:=(B+1)*radius z d
  have rn:=rnon z d
  have rr:radius z d≤r:=le_mul_of_one_le_left rn (by linarith)
  have rb:B*radius z d≤r:=mul_le_mul_of_nonneg_right (by linarith) rn
  have r0:=rn.trans rr
  have rs:r≤rad B z d v:=le_add_of_nonneg_right (sqrt_nonneg _)
  have vs:v≤rad B z d v^2:=by
    exact (Real.sq_sqrt h.nn).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg v)
      (le_add_of_nonneg_left r0) 2)
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have f:=mul_le_mul (show ‖z‖≤radius z d from le_add_of_nonneg_right (sqrt_nonneg _))
    (h.cov_le wt) (norm_nonneg _) rn
  have e:=mul_le_mul rb vs h.nn r0
  have y:=mul_le_mul rr (pow_le_pow_left₀ rn (rr.trans rs) 2) (sq_nonneg _) r0
  change _≤3*r*rad B z d v^2
  linarith only [skew_le z d,f,e,y]


#print axioms jet_bound
end One.Refit
end EvenFit
end OrdinaryWildThreeHalves
