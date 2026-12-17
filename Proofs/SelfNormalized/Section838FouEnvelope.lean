import SelfNormalized.Section838FouTrial
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

variable {n k p:ℕ} {ν:ProbabilityMeasure ℝ} {B c:ℝ} {z d:ℂ}

def realTilt (z d a b:ℂ) (w:ℝ) :=
  z.re*w-d.re*w^2+a.re*(w^2-1)+b.re*(w^3-1)

def amplitude (ν:ProbabilityMeasure ℝ) (z d a b:ℂ):=
  ∫w, exp (realTilt z d a b w) ∂(ν:Measure ℝ)

def envelope (ν:ProbabilityMeasure ℝ) (z d a b:ℂ):=
  max (amplitude ν z d a b) (exp (z.re^2/2-d.re))

theorem envelope_pos (ν:ProbabilityMeasure ℝ) (z d a b:ℂ) :
    0<envelope ν z d a b:= (exp_pos _).trans_le (le_max_right ..)

theorem phase_eq (z d a b:ℂ) (w:ℝ) :
    (w:ℂ)*z-((w:ℂ)^2*d-poly a b w) =
      ((-(a.im+b.im):ℝ):ℂ)*Complex.I + ((realTilt z d a b w:ℂ) +
        ((cubicPhase z.im (a.im-d.im) b.im w:ℂ)*Complex.I)):=by
  apply Complex.ext <;>
    simp [poly,realTilt,cubicPhase,←Complex.ofReal_pow,Complex.mul_re,Complex.mul_im] <;>ring

theorem moved_modulus (ν:ProbabilityMeasure ℝ) (z d a b:ℂ) :
    ‖moved ν z d (poly a b)‖=
    ‖∫w,(exp (realTilt z d a b w):ℂ)*Complex.exp
       ((cubicPhase z.im (a.im-d.im) b.im w:ℂ)*Complex.I) ∂(ν:Measure ℝ)‖:=by
  unfold moved
  simp_rw [phase_eq,Complex.exp_add,←Complex.ofReal_exp]
  rw [integral_const_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

def friction (c:ℝ):=min (1/2) (exp (-6)*c)
theorem gaussian_decay (ν:ProbabilityMeasure ℝ) (c:ℝ) (z d a b:ℂ):
    ‖G z d‖≤envelope ν z d a b*exp (-(friction c)*min 1 (z.im^2)):=by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_nonneg _))
  rw [G,Complex.norm_exp,←Real.exp_add,core,Complex.sub_re,Complex.div_ofNat_re,sq,Complex.mul_re]
  have h:=mul_le_mul_of_nonneg_right (min_le_left (1/2:ℝ) (exp (-6)*c))
    (le_min zero_le_one (sq_nonneg z.im))
  unfold friction;apply Real.exp_le_exp.mpr
  linarith only [h,min_le_right (1:ℝ) (z.im^2)]

theorem damped_mass (wt:weightClass ν B) (gap:Gap3 ν c) (z d a b:ℂ)
    (bd:∀w,|w|≤B→|realTilt z d a b w|≤3) :
    mass ν z d a b≤envelope ν z d a b*exp (-(friction c)*min 1 (z.im^2)):=by
  refine max_le ?_ (gaussian_decay ..)
  rw [moved_modulus]
  refine (damp3 wt gap _ _ _ _ (by unfold realTilt;fun_prop) bd).trans ?_
  exact mul_le_mul (le_max_left ..) (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..)) (le_min zero_le_one (sq_nonneg _))))
    (exp_nonneg _) (envelope_pos ..).le
theorem fit_product {ι : Type*} (S : Finset ι) (g m e : ι → ℝ)
    (gn : ∀ i, 0 ≤ g i) (gm : ∀ i, g i ≤ m i) (en : ∀ i, 0 ≤ e i)
    (b : ∀ i, m i ≤ g i + m i * e i) :
    (∏ i ∈ S, m i) ≤ (∏ i ∈ S, g i) + (∏ i ∈ S, m i) * (∑ i ∈ S, e i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    have mn := fun j => (gn j).trans (gm j)
    have a := mul_le_mul_of_nonneg_right (b i) (prod_nonneg (s:=S) fun j _ => gn j)
    have d := mul_le_mul_of_nonneg_left (prod_le_prod (s:=S) (fun j _ => gn j)
      (fun j _ => gm j)) (mul_nonneg (mn i) (en i))
    linarith only [mul_le_mul_of_nonneg_left ih (mn i),a,d]

theorem real_eq {a b:ℂ} (ν:ProbabilityMeasure ℝ)
    (hz:z.im=0) (hd:d.im=0) (ha:a.im=0) (hb:b.im=0):
    envelope ν z d a b=mass ν z d a b:=by
  have h:‖moved ν z d (poly a b)‖=amplitude ν z d a b:=by
    rw [moved_modulus]
    simp only [SelfNormalized.WildFitted.cubicPhase,hz,ha,hb,hd,zero_sub,neg_zero,
      zero_mul,add_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one]
    rw [integral_complex_ofReal,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (integral_nonneg (fun w=>exp_nonneg _))]
    rfl
  simp [envelope,mass,h,G,core,Complex.norm_exp,sq,Complex.mul_re,Complex.div_ofNat_re,hz]

theorem real_product (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν)
    (z d a b:Fin n→ℂ) (hz:∀i,(z i).im=0) (hd:∀i,(d i).im=0)
    (ha:∀i,(a i).im=0) (hb:∀i,(b i).im=0)
    (small:cost B z d (fun i=>polyCost B (a i) (b i)) ≤ 1/16):
    (∏i,envelope ν (z i) (d i) (a i) (b i))≤2*‖Complex.exp (∑i,core (z i) (d i))‖:=by
  let v:=fun i=>polyCost B (a i) (b i)
  let r:=fun i=>(B+1)*radius (z i) (d i)
  let t:=fun i=>rad B (z i) (d i) (v i)
  let o:=fun i=>3*r i*t i^2
  let e:=fun i=>price*t i^4
  let m:=fun i=>mass ν (z i) (d i) (a i) (b i)
  let f:=fun i=>‖G (z i) (d i)‖
  have cp:=price_pos
  have rn(i):0≤r i:=mul_nonneg (by positivity) (rnon ..)
  have mn(i):0≤m i:=(norm_nonneg _).trans (le_max_right ..)
  have en(i):0≤e i:=by unfold e;positivity
  have on(i):0≤o i:=mul_nonneg (mul_nonneg (by norm_num) (rn i)) (sq_nonneg _)
  have fm(i):f i≤m i:=le_max_right ..
  have h(i):m i≤f i+m i*(e i+o i):=by
    have j:=centered_poly wt mm (a i) (b i)
    have w:‖moved ν (z i) (d i) (poly (a i) (b i))‖≤m i:=le_max_left ..
    have q:=moved_relative wt bn mm j (z i) (d i) w (fm i)
    have g:=jet_bound wt bn j (z i) (d i)
    refine max_le ?_ (le_add_of_nonneg_right (mul_nonneg (mn i) (add_nonneg (en i) (on i))))
    have u:=norm_sub_norm_le (moved ν (z i) (d i) (poly (a i) (b i)))
      (G (z i) (d i)*(1+jet ν (z i) (d i) (poly (a i) (b i))))
    have l:=norm_add_le (1:ℂ) (jet ν (z i) (d i) (poly (a i) (b i)))
    rw [norm_one] at l
    rw [norm_mul] at u
    have a1:=mul_le_mul_of_nonneg_left (l.trans (add_le_add le_rfl g)) (norm_nonneg (G (z i) (d i)))
    have a2:=mul_le_mul_of_nonneg_right (fm i) (on i)
    change _ ≤ m i*e i at q
    change _ ≤ f i*(1+o i) at a1
    unfold f at *
    linarith only [u,a1,q,a2]
  have b₀:=fit_product univ f m (fun i=>e i+o i) (fun _=>norm_nonneg _) fm
    (fun i=>add_nonneg (en i) (on i)) h
  rw [sum_add_distrib] at b₀
  have q:(∑i,o i)^2≤9*(∑i,r i^2)*(∑i,t i^4):=by
    have a:=(Finset.sum_mul_sq_le_sq_mul_sq univ r (fun i=>t i^2))
    simp only [←pow_mul,show 2*2=4 from rfl] at a
    have u:(∑i,o i)=3*∑i,r i*t i^2:=by simp only [o,mul_sum,mul_assoc]
    rw [u,mul_pow]
    linarith only [a]
  have bound:3*(∑i,e i)+2*(∑i,o i)^2≤cost B z d v:=by
    change 3*(∑i,price*t i^4)+2*(∑i,o i)^2≤(3*price+18*(∑i,r i^2))*∑i,t i^4
    rw [←mul_sum]
    linarith only [q]
  have lim:(∑i,e i)+(∑i,o i)≤1/2:=by
    have k₀:=(bound.trans small)
    have en':0≤∑i,e i:=sum_nonneg fun i _=>en i
    nlinarith only [k₀,en',sq_nonneg ((∑i,o i)-1/2)]
  have hh:=mul_le_mul_of_nonneg_left lim (prod_nonneg (s:=univ) fun i _=>mn i)
  simp_rw [fun i=>real_eq ν (hz i) (hd i) (ha i) (hb i)]
  rw [Complex.exp_sum,norm_prod]
  change (∏i,m i)≤2*∏i,f i
  linarith only [b₀,hh]
#print axioms real_product


end EvenFit.One.Refit
end OrdinaryWildThreeHalves
