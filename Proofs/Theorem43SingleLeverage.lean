import Theorem43SingleQuantile

/-!
# Ordinary single wild bootstrap for the maximum of absolute self-normalized sums

All results in this file use SelfNormalized.WildCube.Leverage.

* all_large and quadratic establish a finite-sample coverage rate for bounded
  Gaussian scale mixtures. The sharp upper bound holds for p ≥ n and
  n² ≤ p (1+log p)^(5/2). In particular at_square covers p ≥ n².
* envelope and uniform_adaptive bound sums of fitted coordinate tail
  probabilities simultaneously over data-dependent sets of columns.
* sparse_coverage permits a bounded number of arbitrary changes per row in
  a coupling. The changed coordinates can depend on the entire pair of rows.
* full_control and cutoff_adaptive give a common good event for every level
  of the actual fitted cutoff. adaptive_deletion transfers coverage estimates
  in both directions when only a small set of fitted columns is removed.

No theorem here assumes the observations are independent of the fitted
cutoff. The unrestricted upper bound in Theorem43Single remains unproved.
The last theorem compares two procedures. It does not establish that either
has a particular coverage rate without an independent estimate for the other.
-/

/-! ## 1. An exponential estimate for independent weighted terms -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

theorem one_exp {x d:ℝ} (small : |x| ≤ d) (du:d≤1) :
    exp x ≤ 1+x+(1/2+d)*x^2 := by
  have b := (le_abs_self _).trans (Real.exp_bound (small.trans du) (by decide:0<3))
  norm_num [Finset.sum_range_succ,Nat.factorial] at b
  have k : |x|^3 ≤ d*x^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right small (sq_nonneg _)
  linarith only [b,k,pow_nonneg (abs_nonneg x) 3]

theorem lin_mgf (h:matching ν B) {c d:ℝ} (small: |c| *B ≤ d) (du:d≤1) :
    0 < (∫ w, exp (c*w) ∂(ν:Measure ℝ)) ∧
    (∫ w, exp (c*w) ∂(ν:Measure ℝ)) ≤ exp ((1/2+d)*c^2) := by
  let μ:Measure ℝ:=ν
  have wi:Integrable (fun w=>w) μ:=(integrable_const B).mono' measurable_id.aestronglyMeasurable h.2.1
  have si:Integrable (fun w:ℝ=>w^2) μ:=by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans h.2.2.2.1)
  have m:∀ᵐ w ∂μ, |c*w|≤d:=by
    filter_upwards [h.2.1] with w hw
    rw [abs_mul];exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans small
  have ei:Integrable (fun w=>exp (c*w)) μ:=by
    apply (integrable_const (exp d)).mono' (by fun_prop : Measurable (fun w:ℝ=>exp (c*w))).aestronglyMeasurable
    filter_upwards [m] with w hw
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans hw)
  refine ⟨integral_exp_pos ei,?_⟩
  have v : (∫ w, exp (c*w) ∂μ) ≤
      ∫ w, (1+c*w)+((1/2+d)*c^2)*w^2 ∂μ:=by
    apply integral_mono_ae ei (((integrable_const _).add (wi.const_mul _)).add (si.const_mul _))
    filter_upwards [m] with w hw
    simp only [Pi.add_apply]
    rw [mul_assoc (1/2+d),←mul_pow]
    exact one_exp hw du
  erw [integral_add ((integrable_const (1:ℝ)).add (wi.const_mul c)) (si.const_mul ((1/2+d)*c^2)),
    integral_add (integrable_const _) (wi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul] at v
  unfold μ at v
  rw [h.2.2.1,h.2.2.2.1,mul_zero,add_zero,mul_one,add_comm] at v
  exact v.trans (add_one_le_exp _)

theorem exp_sum_bound (ν:ProbabilityMeasure ℝ) (f:Fin n→ℝ→ℝ) (r:Line n) (b:ℝ)
    (one:∀i,0<(∫ w,exp (f i w) ∂(ν:Measure ℝ)) ∧
      (∫ w,exp (f i w) ∂(ν:Measure ℝ))≤exp (r i)):
    (weights ν n).real {w|b≤∑i,f i (w i)} ≤ exp (-b + ∑i,r i):=by
  let T:=fun w:Line n=>∑i,f i (w i)
  have eq : mgf T (weights ν n) 1 = ∏i, ∫ w,exp (f i w) ∂(ν:Measure ℝ) :=by
    simp only [mgf,T,one_mul,Real.exp_sum]
    exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ)
      (fun i w=>exp (f i w)) (fun _=>⟨(ν:Measure ℝ)⟩)
      (fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ)))
  have pos : 0<mgf T (weights ν n) 1:=eq.symm ▸ Finset.prod_pos (fun i _=>(one i).1)
  have cap:mgf T (weights ν n) 1≤exp (∑i,r i):=by
    rw [eq,Real.exp_sum]
    exact Finset.prod_le_prod (fun i _=>(one i).1.le) (fun i _=>(one i).2)
  apply (measure_ge_le_exp_mul_mgf (μ:=weights ν n) (X:=T) b zero_le_one
    (mgf_pos_iff.mp pos)).trans
  rw [neg_mul,one_mul,exp_add]
  exact mul_le_mul_of_nonneg_left cap (exp_nonneg _)

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 2. A conditional absolute tail with leading exponent one half -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

def regular (B t:ℝ) (c:Line n) :=
  power c=t^2 ∧ ∀i, 2*coef B*t^2*|c i|≤1

theorem linear (h:matching ν B) (ti:1≤t^2) {c:Line n} (ok:regular B t c):
    (weights ν n).real {w|t^2-1≤∑i,c i*w i}≤exp (2-t^2/2):=by
  have tp:=zero_lt_one.trans_le ti
  have dc:B≤2*coef B:=by unfold coef;nlinarith [sq_nonneg (B-1)]
  have u(i): |c i| *B ≤ 1/t^2:=by
    apply (le_div_iff₀ tp).mpr
    apply le_trans _ (ok.2 i)
    nlinarith only [mul_le_mul_of_nonneg_right dc (mul_nonneg (abs_nonneg (c i)) tp.le)]
  apply (exp_sum_bound ν (fun i w=>c i*w) (fun i=>(1/2+1/t^2)*(c i)^2) _
    (fun i=>lin_mgf h (u i) (one_div_le_one_div_of_le zero_lt_one ti |>.trans (by norm_num)))).trans_eq
  rw [←Finset.mul_sum,show ∑i,(c i)^2=t^2 from ok.1]
  congr 1
  field_simp; ring

theorem square_mgf (h:matching ν B) (ti:1≤t^2) {c:ℝ} (ok:2*coef B*t^2*|c|≤1):
    let f:=fun w:ℝ=>t^2*c^2*(1-w^2)
    0<(∫ w,exp (f w) ∂(ν:Measure ℝ)) ∧
    (∫ w,exp (f w) ∂(ν:Measure ℝ))≤exp ((1/4)*c^2):=by
  intro f
  let D:=coef B
  have d:1≤D:=le_add_of_nonneg_right (sq_nonneg _)
  have dp:=zero_lt_one.trans_le d
  have s: Integrable (fun w:ℝ=>w^2) (ν:Measure ℝ):=by
    by_contra bad
    exact zero_ne_one ((integral_undef bad).symm.trans h.2.2.2.1)
  have z:(∫ w, 1-w^2 ∂(ν:Measure ℝ)) = 0:=by
    rw [integral_sub (integrable_const _) s,h.2.2.2.1,integral_const];simp
  have b:∀ᵐ w ∂(ν:Measure ℝ),|1-w^2|≤D:=by
    filter_upwards [h.2.1] with w hw
    have r:=pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at r
    unfold D coef
    exact abs_le.mpr ⟨by linarith,by nlinarith⟩
  have l:D*t^2*|c|≤1/2:=by unfold D;linarith
  have u:|c|≤1:=by nlinarith [le_mul_of_one_le_left (abs_nonneg c) (one_le_mul_of_one_le_of_one_le d ti)]
  have a: |D*t^2*c^2|≤1:=by
    rw [abs_of_nonneg (by positivity),←sq_abs c,sq |c|,←mul_assoc (D*t^2) |c|]
    exact (mul_le_of_le_one_right (by positivity) u).trans (by linarith)
  have r:=mgf_one (fun w=>1-w^2) (by fun_prop) z b d (by positivity:0≤1/D)
    (by rw [one_div,inv_mul_cancel₀ dp.ne']) a
  have eq(w):1/D*(D*t^2*c^2*(1-w^2))=f w:=by unfold f;field_simp;ring
  simp_rw [eq] at r
  refine ⟨r.1,r.2.trans (exp_le_exp.mpr ?_)⟩
  have m:=pow_le_pow_left₀ (by positivity) l 2
  rw [mul_pow,sq_abs] at m
  apply le_trans _ (show (D*t^2)^2*c^2*c^2≤1/4*c^2 by
    exact mul_le_mul_of_nonneg_right (m.trans (by norm_num)) (sq_nonneg _))
  apply le_of_eq;field_simp;ring

def charge (t:ℝ):=3*exp (2-t^2/2)
theorem ratio_bound (h:matching ν B) (tp:0<t) (ti:1≤t^2) {c:Line n} (ok:regular B t c):
    (weights ν n).real {w|t<ratio c w}≤charge t:=by
  have neg:regular B t (-c):=by
    constructor
    · simpa [power] using ok.1
    · intro i;simpa using ok.2 i
  have low:(weights ν n).real {w|t^2≤∑i,t^2*(c i)^2*(1-(w i)^2)}≤exp (2-t^2/2):=by
    apply (exp_sum_bound ν (fun i w=>t^2*(c i)^2*(1-w^2)) (fun i=>1/4*(c i)^2) _
      (fun i=>square_mgf h ti (ok.2 i))).trans
    rw [←Finset.mul_sum,show ∑i,(c i)^2=t^2 from ok.1]
    exact exp_le_exp.mpr (by linarith)
  rw [charge,show (3:ℝ)*exp (2-t^2/2)=exp (2-t^2/2)+exp (2-t^2/2)+exp (2-t^2/2) by ring]
  apply le_trans _ ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add (linear h ti ok) (linear h ti neg))) low))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  change t<ratio c w at hw
  let y:=∑i,(w i*c i)^2
  by_cases sm:y≤t^2-1
  · right
    change t^2≤∑i,t^2*(c i)^2*(1-(w i)^2)
    have e:(∑i,t^2*(c i)^2*(1-(w i)^2))=t^2*(t^2-y):=by
      rw [show t^2-y=∑i,((c i)^2-(w i*c i)^2) by rw [Finset.sum_sub_distrib];exact congrArg (fun r=>r-y) ok.1.symm,
        Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _=>by ring)
    rw [e]
    exact le_mul_of_one_le_right (sq_nonneg _) (by linarith)
  have yp:0<y:=by linarith
  have root:0<√y:=by positivity
  change t < |(∑i,w i*c i)/√y| at hw
  rw [abs_div,abs_of_pos root] at hw
  have m:t^2-1≤t*√y:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt yp.le]
    nlinarith [mul_le_mul_of_nonneg_left (not_le.mp sm).le (sq_nonneg t)]
  have d:=m.trans ((lt_div_iff₀ root).mp hw).le
  left
  rcases le_abs.mp d with l|l
  · left;simpa [mul_comm] using l
  · right
    change t^2-1≤∑i,(-c) i*w i
    simpa [mul_comm,Finset.sum_neg_distrib] using l

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 3. Gaussian exceptions for one uncentered column -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

def bad (s:Line n) (K t:ℝ):Set (Line n):=
  {z|power z<(n:ℝ)/4} ∪ {z | √((n:ℝ)*K)*(4*t)< |∑i,s i*z i|} ∪
    ⋃i,{z|4*t< |z i|}

theorem bad_meas (s:Line n) (K t:ℝ):MeasurableSet (bad s K t):=by
  refine MeasurableSet.union (MeasurableSet.union ?_ ?_) (MeasurableSet.iUnion fun i=>?_)
  · exact measurableSet_lt (by unfold power;fun_prop) measurable_const
  · exact measurableSet_lt measurable_const (by fun_prop)
  · exact measurableSet_lt measurable_const (by fun_prop)

theorem lower_tail (n:ℕ) :
    (iidNormal n).real {z|power z<(n:ℝ)/4} ≤ exp (-(n:ℝ)/8):=by
  let k:=fun z:Line n=>kernel ((n:ℝ)/4) 1 (quadratic (fun _=>1) z)
  let S:={z:Line n | power z<(n:ℝ)/4}
  have ms:MeasurableSet S:=measurableSet_lt (by unfold power;fun_prop) measurable_const
  have ki : Integrable k (iidNormal n):=kernel_integrable _ (fun _=>zero_le_one) zero_le_one
  have bd:(iidNormal n).real S ≤ ∫z,k z ∂iidNormal n:=by
    have b:=integral_mono ((integrable_const (1:ℝ)).indicator ms) ki
    rw [integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one] at b
    apply b
    intro z
    by_cases m:z∈S
    · rw [indicator_of_mem m]
      change power z<(n:ℝ)/4 at m
      simp only [k,kernel,quadratic,one_mul]
      exact one_le_exp (by unfold power at m;linarith)
    rw [indicator_of_not_mem m]
    exact exp_nonneg _
  apply bd.trans
  unfold k
  rw [gaussian_laplace _ (fun _=>zero_le_one) zero_le_one]
  apply exp_le_exp.mpr
  have l:(1:ℝ)/2≤log (1+1):=by
    have b:=Real.log_le_sub_one_of_pos (by norm_num:0<((1:ℝ)+1)⁻¹)
    rw [log_inv] at b;linarith
  simp only [logTilt,one_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) n)]

theorem bad_bound [NeZero n] {s:Line n} (kp:1≤K) (r:Range s K) (tp:0<t)
    (big:64*t^2≤n):
    (iidNormal n).real (bad s K t) ≤ (2*(n:ℝ)+3)*exp (-8*t^2):=by
  have dp:0<4*t:=by positivity
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have kp':=zero_lt_one.trans_le kp
  have su:‖vec s‖≤√((n:ℝ)*K):=by
    apply le_sqrt_of_sq_le
    rw [norm_sq]
    change (∑i,(s i)^2)≤_
    simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(r i).2))
  have first: (iidNormal n).real {z|power z<(n:ℝ)/4} ≤ exp (-8*t^2) :=
    (lower_tail n).trans (exp_le_exp.mpr (by linarith))
  have second:(iidNormal n).real {z | √((n:ℝ)*K)*(4*t)< |∑i,s i*z i|} ≤ 2*exp (-8*t^2):=by
    have m:=proj_tail (vec s) (by positivity) su dp
    rw [show -((4*t)^2/2)= -8*t^2 by ring] at m
    simp_rw [proj,dot] at m
    exact m
  have third(i:Fin n):(iidNormal n).real {z | 4*t< |z i|} ≤ 2*exp (-8*t^2):=by
    let a:=fun j:Fin n=>if i=j then (1:ℝ) else 0
    have l:‖vec a‖≤1:=by
      apply le_of_sq_le_sq _ zero_le_one
      rw [norm_sq]
      change (∑j,(a j)^2)≤_
      simp [a,ite_pow]
    have b(z:Line n):proj (vec a) z=z i:=by
      rw [proj,dot]
      change (∑j,a j*z j)=_
      simp [a]
    have m:=proj_tail _ zero_lt_one l dp
    rw [show -((4*t)^2/2)= -8*t^2 by ring,one_mul] at m
    simp_rw [b] at m
    exact m
  apply ((measureReal_union_le ..).trans (add_le_add
    ((measureReal_union_le ..).trans (add_le_add first second))
    ((measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _=>third i)))).trans_eq
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 4. Leverage after subtracting the sample mean -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

def avg (x:Line n):ℝ:= (∑i,x i)/(n:ℝ)
def residual (x:Line n):Line n:=fun i=>x i-avg x

theorem residual_power [NeZero n] (x:Line n):
    power (residual x) = power x - n*(avg x)^2 :=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have k:(n:ℝ)*avg x=∑i,x i:=by unfold avg;field_simp
  have e(i):(residual x i)^2=(x i)^2-x i*(2*avg x)+(avg x)^2:=by unfold residual;ring
  simp_rw [power,e,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,←k]
  ring

theorem residual_bounds [NeZero n] {s z:Line n} (kp:1≤K) (sc:Range s K) (_tp:0<t)
    (big:128*K*t^2≤n) (ok:z∉bad s K t):
    (n:ℝ)/8≤power (residual (times s z)) ∧ ∀i,(residual (times s z) i)^2≤64*K*t^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have kp':=zero_lt_one.trans_le kp
  let x:=times s z
  have den:(n:ℝ)/4≤power z:=not_lt.mp (fun h=>ok (Or.inl (Or.inl h)))
  have me:|∑i,x i|≤√((n:ℝ)*K)*(4*t):=not_lt.mp (fun h=>ok (Or.inl (Or.inr h)))
  have mz(i):|z i|≤4*t:=not_lt.mp (fun h=>ok (Or.inr (mem_iUnion.mpr ⟨i,h⟩)))
  have mm:(n:ℝ)*(avg x)^2≤16*K*t^2:=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) me 2
    rw [sq_abs,mul_pow,sq_sqrt (by positivity)] at h
    rw [avg,div_pow,←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h np.le]
  constructor
  · rw [residual_power]
    have cmp:power z≤power x:=by
      apply Finset.sum_le_sum
      intro i _
      change _ ≤ (s i*z i)^2
      rw [mul_pow];exact le_mul_of_one_le_left (sq_nonneg _) (sc i).1
    change _ ≤ power x - n*(avg x)^2
    linarith
  intro i
  have e:(x i)^2≤K*(4*t)^2:=by
    change (s i*z i)^2≤_
    rw [mul_pow]
    apply mul_le_mul (sc i).2 _ (sq_nonneg _) kp'.le
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (mz i) 2
  change (x i-avg x)^2≤_
  nlinarith only [sq_nonneg (x i+avg x),e,(le_mul_of_one_le_left (sq_nonneg (avg x)) n1).trans mm]

theorem column_bound [NeZero n] {s z:Line n} (kp:1≤K) (sc:Range s K) (tp:0<t) (ti:1≤t^2)
    (wt:matching ν B) (big:128*K*t^2≤n) (lg:2048*(coef B)^2*K*t^8≤n) (ok:z∉bad s K t):
    (weights ν n).real {w|t<score w (times s z)} ≤ charge t:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let y:=residual (times s z)
  obtain ⟨den,each⟩:=residual_bounds kp sc tp big ok
  change (n:ℝ)/8≤power y at den
  have dp:0<power y:=by linarith
  let a:=t/√(power y)
  have ap:0<a:=by unfold a;positivity
  have aa:a^2*power y=t^2:=by
    rw [show a=t/√(power y) from rfl,div_pow,sq_sqrt dp.le,div_mul_cancel₀ _ dp.ne']
  have reg:regular B t (fun i=>a*y i):=by
    constructor
    · simpa only [power,mul_pow,←Finset.mul_sum] using
        (show (∑i,(a*y i)^2)=t^2 by simp_rw [mul_pow,←Finset.mul_sum];exact aa)
    intro i
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,sq_abs,mul_pow a (y i)]
    change (2*coef B*t^2)^2*(a^2*(y i)^2)≤_
    apply le_of_mul_le_mul_right _ dp
    rw [show (2*coef B*t^2)^2*(a^2*(y i)^2)*power y=
      4*(coef B)^2*t^4*(y i)^2*(a^2*power y) by ring,aa]
    have ci:(y i)^2≤64*K*t^2:=each i
    linarith only [den,lg,mul_le_mul_of_nonneg_left ci (show 0≤(coef B)^2*t^6 by positivity)]
  have m:=ratio_bound wt tp ti reg
  simp_rw [ratio_scale y _ ap] at m
  exact m

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 5. A bounded comparison function on independent Gaussian columns -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

abbrev Inputs (n p:ℕ):=Fin p→Line n
abbrev law (n p:ℕ):=vecLaw (iidNormal n) p

def input (s:Rows n p) (x:Inputs n p):Rows n p:=act s (fun i j=>x j i)
theorem push (s:Rows n p):MeasurePreserving (input s) (law n p) (profile s):=by
  have tr:MeasurePreserving (fun x:Rows n p=>fun j i=>x i j) (arrayLaw n p) (law n p):=
    Concentration.transpose (fun _=>⟨normalRef,inferInstance⟩) n
  have m:Measurable (input s):=by unfold input act;fun_prop
  refine ⟨m,?_⟩
  rw [←tr.map_eq,Measure.map_map m tr.measurable]
  rfl

def exceptional (s:Rows n p) (K t:ℝ):Set (Inputs n p):=
  ⋃j,{x|x j∈bad (ScaleMix.column s j) K t}

theorem exceptional_m (s:Rows n p) (K t:ℝ):MeasurableSet (exceptional s K t):=
  MeasurableSet.iUnion fun j=>(bad_meas _ _ _).preimage (measurable_pi_apply j)

theorem exceptional_bound [NeZero n] {s:Rows n p} (kp:1≤K) (sc:scales s K)
    (tp:0<t) (bi:64*t^2≤n):
    (law n p).real (exceptional s K t)≤p*((2*(n:ℝ)+3)*exp (-8*t^2)):=by
  have b(j:Fin p):(law n p).real {x|x j∈bad (ScaleMix.column s j) K t}≤
      (2*(n:ℝ)+3)*exp (-8*t^2):=by
    have m:=Information.marginal (μ:=iidNormal n) j
    have eq:=m.measure_preimage (bad_meas (ScaleMix.column s j) K t).nullMeasurableSet
    exact (congrArg ENNReal.toReal eq).trans_le (bad_bound kp (sc j) tp bi)
  apply (measureReal_iUnion_fintype_le _).trans
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i)

-- The auxiliary map is used only to establish a probability inequality.
open scoped Classical in
def guard (s:Rows n p) (K t:ℝ) (x:Inputs n p):Rows n p:=
  fun i j=>if x j∈bad (ScaleMix.column s j) K t then 0 else input s x i j

theorem guard_meas (s:Rows n p) (K t:ℝ):Measurable (guard s K t):=by
  apply measurable_pi_lambda;intro i;apply measurable_pi_lambda;intro j
  exact Measurable.ite ((bad_meas _ _ _).preimage (measurable_pi_apply j))
    measurable_const ((measurable_pi_apply _).comp ((measurable_pi_apply _).comp (push s).measurable))

theorem guard_eq (s:Rows n p) {x:Inputs n p} (hx:x∉exceptional s K t):
    guard s K t x=input s x:=by
  funext i j
  have f:x j∉bad (ScaleMix.column s j) K t:=fun g=>hx (mem_iUnion.mpr ⟨j,g⟩)
  simp only [guard,if_neg f]

variable [NeZero p]

omit [NeZero p] in
theorem guard_tail [NeZero n] {s:Rows n p} (kp:1≤K) (sc:scales s K) (tp:0<t)
    (ti:1≤t^2) (wt:matching ν B) (big:128*K*t^2≤n) (lg:2048*(coef B)^2*K*t^8≤n)
    (x:Inputs n p) (j:Fin p):
    (weights ν n).real {w|t<score w (fun i=>guard s K t x i j)} ≤ charge t:=by
  by_cases hx:x j∈bad (ScaleMix.column s j) K t
  · simp [guard,hx,score,not_lt.mpr tp.le,charge]
    positivity
  simp only [guard,if_neg hx]
  exact column_bound kp (sc j) tp ti wt big lg hx

theorem identity_load (p:ℕ):Load (1:Matrix (Fin p) (Fin p) ℝ) 1 1:=by
  refine ⟨zero_le_one,zero_le_one,?_,?_⟩
  · intro j; simp [Matrix.one_apply,ite_eq_right_iff]
  · intro i; simp [Matrix.one_apply,ite_eq_right_iff]

theorem guard_control [NeZero n] {s:Rows n p} (kp:1≤K) (sc:scales s K) (tp:0<t)
    (ti:1≤t^2) (wt:matching ν B) (big:128*K*t^2≤n) (lg:2048*(coef B)^2*K*t^8≤n):
    Control (wildCDF ν t ∘ guard s K t) (fun j=>skipCDF 1 ν t j ∘ guard s K t) (charge t) 1:=by
  have m:=guard_meas s K t
  refine ⟨(wildCDF_measurable ν t).comp m,fun _=>wildCDF_mem ν t _,
    fun j=>(skip_m 1 j t ν).comp m,fun _ _=>⟨measureReal_nonneg,measureReal_le_one⟩,
    ?_,fun x=>skip_total (identity_load p) ν t _,?_⟩
  · intro j x
    simp only [Function.comp_apply,skip_eq]
    refine ⟨measureReal_nonneg,le_trans ?_ (guard_tail kp sc tp ti wt big lg x j)⟩
    apply measureReal_mono _ (measure_ne_top _ _)
    rintro w ⟨hw,no⟩
    change t<score w (fun i=>guard s K t x i j)
    apply lt_of_not_ge;intro g
    apply no;apply (passes_iff t (guard s K t x) w).mpr;intro l
    by_cases e:l=j
    · subst l;exact g
    exact hw l (by simp [Matrix.one_apply,e])
  intro j x y eq
  change (weights ν n).real (avoid 1 t j (guard s K t x)) =
    (weights ν n).real (avoid 1 t j (guard s K t y))
  congr 1
  have e(l:Fin p) (h:(1:Matrix (Fin p) (Fin p) ℝ) l j=0):
      (fun i=>guard s K t x i l)=(fun i=>guard s K t y i l):=by
    have ne:l≠j:=by rintro rfl;simp at h
    by_cases hx:x l∈bad (ScaleMix.column s l) K t
    · have hy:y l∈bad (ScaleMix.column s l) K t:=by rw [←eq l ne];exact hx
      simp only [guard,if_pos hx,if_pos hy]
    · have hy:y l∉bad (ScaleMix.column s l) K t:=by rw [←eq l ne];exact hx
      simp only [guard,if_neg hx,if_neg hy,input,act,eq l ne]
  ext w
  exact ⟨fun g l h=>(e l h) ▸ g l h,fun g l h=>(e l h).symm ▸ g l h⟩

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 6. Returning to the conditional CDF of the entire sample -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

theorem concentration {f:Inputs n p→ℝ} {g:Fin p→Inputs n p→ℝ} (ctrl:Control f g u 1)
    {L e:ℝ} (up:0≤u) (lp:0<L) (ep:0<e) (eu:e≤1) (small:64*exp 1*L*u≤e^2):
    let μ:=law n p
    μ.real {x|e/2≤|f x-(∫y,f y ∂μ)|}≤2*exp (-3*L):=by
  intro μ
  let m:=∫ y,f y ∂μ
  let s:=8*L/e
  have sp:0<s:=by unfold s;positivity
  have se:s*(e/2)=4*L:=by unfold s;field_simp;ring
  have s1:s*u≤1:=by
    rw [show s=8*L/e from rfl,div_mul_eq_mul_div,div_le_iff₀ ep]
    have b:1≤exp 1:=one_le_exp zero_le_one
    linarith only [small,show e^2≤e by nlinarith,
      mul_le_mul_of_nonneg_right b (show 0≤L*u by positivity),mul_nonneg lp.le up]
  have cost:exp 1*s^2*u≤L:=by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
    rw [show exp 1*s^2*u*e^2=L*(64*exp 1*L*u) by unfold s;field_simp;ring]
    exact mul_le_mul_of_nonneg_left small lp.le
  let Y:=fun x=>f x-m
  have cap (a:ℝ) (ha:|a|=s):mgf Y μ a≤exp L:=by
    apply (Information.laplace (iidNormal n) ctrl up (show |a| *u≤1 by rw [ha];exact s1)).trans
    rw [←sq_abs a,ha]
    exact exp_le_exp.mpr cost
  have pos:=measure_ge_le_exp_mul_mgf (μ:=μ) (X:=Y) (e/2) sp.le
    (Information.exp_int ctrl.fm ctrl.fr s m)
  have neg:=measure_le_le_exp_mul_mgf (μ:=μ) (X:=Y) (-(e/2)) (neg_nonpos.mpr sp.le)
    (Information.exp_int ctrl.fm ctrl.fr (-s) m)
  have r:=pos.trans (mul_le_mul_of_nonneg_left (cap s (abs_of_pos sp)) (exp_nonneg _))
  have l:=neg.trans (mul_le_mul_of_nonneg_left (cap (-s) ((abs_neg _).trans (abs_of_pos sp))) (exp_nonneg _))
  rw [←exp_add,neg_mul,se,show -(4*L)+L= -3*L by ring] at r
  rw [←exp_add,show -(-s)* -(e/2)+L= -3*L by linarith only [se]] at l
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add r l))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  change e/2 ≤ |Y x| at hx
  exact (le_abs.mp hx).imp id (fun h=>by change Y x≤-_;linarith)

theorem comparison {f y:Inputs n p→ℝ} {g:Fin p→Inputs n p→ℝ} (ctrl:Control f g u 1)
    (ym:Measurable y) (yr:∀x,y x∈Icc (0:ℝ) 1) {S:Set (Inputs n p)} (ms:MeasurableSet S)
    (eq:∀x,x∉S→y x=f x) {L e:ℝ} (up:0≤u) (lp:0<L) (ep:0<e) (eu:e≤1)
    (small:64*exp 1*L*u≤e^2) (exc:(law n p).real S≤e/2) (rem:2*exp (-3*L)≤e/2):
    let μ:=law n p
    μ.real {x|e≤|y x-(∫v,y v ∂μ)|}≤e:=by
  intro μ
  let m:=∫v,y v ∂μ
  let a:=∫v,f v ∂μ
  have yi:=good_int μ ym yr
  have fi:=good_int μ ctrl.fm ctrl.fr
  have b: |m-a|≤e/2:=by
    have r:=ScaleMix.average μ (a:=0) (yi.sub fi) ms
      (fun x h=>show |(y-f) x-0|≤0 by simp [eq x h])
      (fun x=>show |(y-f) x-0|≤1 by simpa using unit_dist (yr x) (ctrl.fr x)) le_rfl
    simp only [Pi.sub_apply,integral_sub yi fi,sub_zero,zero_add] at r
    exact r.trans exc
  have z:μ.real {x|e/2≤|f x-a|}≤e/2:=(concentration ctrl up lp ep eu small).trans rem
  have sum:μ.real S+μ.real {x|e/2≤|f x-a|}≤e:=by
    change μ.real S≤e/2 at exc;linarith only [z,exc]
  apply le_trans _ ((measureReal_union_le ..).trans sum)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  by_cases h:x∈S
  · exact Or.inl h
  right
  change e≤|y x-m| at hx
  rw [eq x h,show f x-m=f x-a+(a-m) by ring] at hx
  rw [abs_sub_comm] at b
  change e/2≤|f x-a|
  linarith only [b,hx.trans (abs_add_le ..)]

theorem deviation [NeZero p] [NeZero n] {s:Rows n p} (kp:1≤K) (sc:scales s K)
    (tp:0<t) (ti:1≤t^2) (wt:matching ν B) (big:128*K*t^2≤n) (lg:2048*(coef B)^2*K*t^8≤n)
    {L e:ℝ} (lp:0<L) (ep:0<e) (eu:e≤1) (small:64*exp 1*L*charge t≤e^2)
    (exc:p*((2*(n:ℝ)+3)*exp (-8*t^2))≤e/2) (rem:2*exp (-3*L)≤e/2):
    (profile s).real (dev s ν t e)≤e:=by
  have ctrl:=guard_control kp sc tp ti wt big lg
  have m:MeasurableSet (dev s ν t e):=measurableSet_le measurable_const
    ((wildCDF_measurable ν t).sub_const _).abs
  have bi:64*t^2≤n:=by nlinarith [mul_le_mul_of_nonneg_right kp (sq_nonneg t)]
  have a:centerCDF s ν t=∫z,(wildCDF ν t ∘ input s) z ∂law n p:=by
    rw [centerCDF,←(push s).map_eq,integral_map (push s).measurable.aemeasurable
      (wildCDF_measurable ν t).aestronglyMeasurable];rfl
  rw [measureReal_def,←(push s).measure_preimage m.nullMeasurableSet,dev,a]
  exact comparison ctrl ((wildCDF_measurable ν t).comp (push s).measurable)
    (fun _=>wildCDF_mem ν t _) (exceptional_m s K t)
    (fun x hx=>by simp only [Function.comp_apply,guard_eq s hx]) (by unfold charge;positivity)
    lp ep eu small ((exceptional_bound kp sc tp bi).trans exc) rem

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 7. Cone comparison for the two means without a variance hypothesis -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

-- We use just the mean-comparison hypotheses from the cone argument.
structure Safe (n p:ℕ) (B K η t:ℝ) : Prop where
  nn: 0≤t
  xp: 1≤t^2
  sm: 1000*toll n (t^2) (height B K)≤1
  den: p*hazard (t^2)≤ceilingJ η
  rare: p*exp (-(t^2))≤toll n (t^2) (height B K)
  cost: toll n (t^2) (height B K)≤9*height B K*sharpScale n p
variable [NeZero n] [NeZero p]
theorem combine (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t)
    (kp:1≤K) (w:Line n)(h:ℝ)(sw:Switch n h)
    {b:ℝ} (wt:∀i,|w i|≤b) (bu:b^2*K≤height B K)
    (q:∀j,(n:ℝ)/2≤‖direction (column s j) w h‖^2 ∧
    |Cone.trace (frame (column s j) w h)-‖direction (column s j) w h‖^2|≤height B K*t^2):
    |(∏j,doneProb (column s j) w h t)-referenceCDF p t|≤
      priceC η*toll n (t^2) (height B K):=by
  let f:=fun j=>doneProb (column s j) w h t
  let g:=fun _:Fin p=>1-tail (t^2)
  have hf(j):f j∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
  have hg(j):g j∈Icc (0:ℝ) 1:=⟨sub_nonneg.mpr (show tail (t^2)≤1 from measureReal_le_one),
    sub_le_self _ (show 0≤tail (t^2) from measureReal_nonneg)⟩
  have he:referenceCDF p t=∏j,g j:=by simp [normal_power p safe.nn,g]
  rw [he]
  apply (prod_dist f g hf hg _).trans
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  apply le_of_mul_le_mul_left _ pp
  rw [Finset.mul_sum]
  have bnd(j):p*|f j-g j|≤priceC η*toll n (t^2) (height B K):=by
    have a:=uniform_tail (scaled_frame (sc j) sw wt bu) safe.xp (ScaleMix.constants B kp).2.2.1
       safe.sm (q j).1 (q j).2 safe.den safe.rare
    rw [←cone_eq _ _ _ safe.nn] at a
    rw [show f j-g j= -((1-doneProb (column s j) w h t)-tail (t^2)) by unfold f g;ring,abs_neg]
    exact a
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) (fun i _=>bnd i)

theorem raw_dist (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K):
    |(profile s).real {x|maximum .absolute x≤t}-referenceCDF p t|≤
      priceC η*toll n (t^2) (height B K):=by
  rw [raw_profile]
  have hh:K≤height B K:=by
    obtain ⟨d,l,_,_,_⟩:=ScaleMix.constants B kp
    unfold height;nlinarith
  apply Leverage.combine s sc safe kp _ _ (raw_switch n) (b:=1) (by simp [ones]) (by simpa)
  intro j
  constructor
  · apply le_trans _ (scaled_bounds (sc j) (ray (ones n) 0)).1
    rw [numerator_sq _ (raw_switch n)];simp [Cone.moment,ones]
  · have h1:0<height B K:=by linarith
    simp [trace_id,dir_id,offset,mul_nonneg h1.le (sq_nonneg t)]

theorem fitted_dist (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K)
    (w:Line n) (ok:w∉badW s B K t) :
    |(profile s).real {x|passes t x w}-referenceCDF p t|≤priceC η*toll n (t^2) (height B K):=by
  have good(j):Good (column s j) w B (t^2) K:=by
    by_contra a; exact ok (mem_iUnion.mpr ⟨j,a⟩)
  rw [fitted_profile]
  exact Leverage.combine s sc safe kp _ _ (center_switch n) (good 0).1 (ScaleMix.constants B kp).2.2.2.2
    fun j=>trace_close kp (sc j) safe.xp safe.sm (good j)

omit [NeZero p] in
theorem badW_bound (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K)
    (h:matching ν B):
    (weights ν n).real (badW s B K t)≤6*toll n (t^2) (height B K):=by
  apply ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun j _=>bad_size h kp (sc j) safe.xp safe.sm))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [safe.rare]
theorem both_means (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K)
    (h:matching ν B) (ep:0<η) (eu:η≤1):
    |(profile s).real {x|maximum .absolute x≤t}-referenceCDF p t|≤budget B K η*sharpScale n p ∧
    |centerCDF s ν t-referenceCDF p t|≤budget B K η*sharpScale n p:=by
  let f:=fun w:Line n=>(profile s).real {x|passes t x w}
  have fi:Integrable f (weights ν n):=by
    have m:= (passes_meas (n:=n) (p:=p) t).preimage
      (measurable_swap (α:=Line n) (β:=Rows n p))
    exact (Gaussian.slice (weights ν n) (profile s) _ m).1
  have hm:centerCDF s ν t=∫w,f w ∂weights ν n:=
    (Gaussian.switch (profile s) (weights ν n) _ (passes_meas t)).2
  rw [hm]
  have pr:=price_nonneg ep eu
  have hn:=zero_le_one.trans (ScaleMix.constants B kp).2.2.1
  have tp:0≤toll n (t^2) (height B K):=by unfold toll;positivity
  have c:(priceC η+6)*toll n (t^2) (height B K)≤budget B K η*sharpScale n p:=by
    rw [budget,mul_assoc];exact mul_le_mul_of_nonneg_left safe.cost (by linarith)
  constructor
  · exact (Leverage.raw_dist s sc safe kp).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num: (0:ℝ)≤6)) tp).trans c)
  apply (average _ fi (badW_meas s B K t) (Leverage.fitted_dist s sc safe kp)
    (fun _=>unit_dist ⟨measureReal_nonneg,measureReal_le_one⟩
      ⟨measureReal_nonneg,measureReal_le_one⟩) (mul_nonneg pr tp)).trans
  rw [add_mul] at c
  exact (add_le_add le_rfl (Leverage.badW_bound s sc safe kp h)).trans c

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 8. Cost of evaluating the two endpoints -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

def noise (p:ℕ):=√(log p*√(log p)/(p:ℝ))
def error (n p:ℕ):=sharpScale n p+noise p
def rate (n p:ℕ):=bandRemainder n p+noise p
def factor (η:ℝ):=1+√(768*exp 1*exp 2*ceilingJ η/prefactor)

theorem factor_one (η:ℝ):1≤factor η:=le_add_of_nonneg_right (sqrt_nonneg _)
theorem error_dom (n p:ℕ):sharpScale n p≤error n p:=le_add_of_nonneg_right (sqrt_nonneg _)
theorem error_rate (n p:ℕ) [NeZero n] [NeZero p]:error n p≤rate n p:=
  add_le_add (lower_band n p).2 le_rfl

theorem factor_sq (η:ℝ):768*exp 1*exp 2*ceilingJ η≤(factor η)^2*prefactor:=by
  rw [←div_le_iff₀ pre_pos]
  let x:=768*exp 1*exp 2*ceilingJ η/prefactor
  by_cases xp:0≤x
  · exact (sq_sqrt xp).symm.le.trans (pow_le_pow_left₀ (sqrt_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)
  exact (le_of_not_ge xp).trans (sq_nonneg _)

theorem small_charge (n p:ℕ) (tp:0<t) (lp:1≤log p) (pp:0<(p:ℝ))
    (upper:t^2≤3*log p) (den:p*hazard (t^2)≤ceilingJ η):
    64*exp 1*log p*charge t≤(factor η*error n p)^2:=by
  have l:=zero_lt_one.trans_le lp
  have tv:t≤2*√(log p):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt l.le]
    linarith
  have a:(p:ℝ)*(2*hazard (t^2))≤2*ceilingJ η:=by linarith
  rw [density_at tp,←mul_div_assoc,div_le_iff₀ tp] at a
  have jp:0≤ceilingJ η:=by
    apply le_of_mul_le_mul_right _ (show 0<2*t by positivity)
    linarith only [a,show 0≤(p:ℝ)*(prefactor*exp (-t^2/2)) from mul_nonneg pp.le
      (mul_nonneg pre_pos.le (exp_nonneg _))]
  have b: (p:ℝ)*(prefactor*exp (-t^2/2))≤4*ceilingJ η*√(log p):=by
    linarith only [a,mul_le_mul_of_nonneg_left tv jp]
  have c:noise p≤error n p:=le_add_of_nonneg_left (by unfold sharpScale;positivity)
  rw [mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (show 0≤noise p from sqrt_nonneg _) c 2) (sq_nonneg _))
  rw [noise,sq_sqrt (by positivity),←mul_div_assoc,le_div_iff₀ pp]
  apply le_of_mul_le_mul_right _ pre_pos
  rw [charge,sub_eq_add_neg,exp_add,←neg_div]
  linarith only [mul_le_mul_of_nonneg_left b (show 0≤192*exp 1*exp 2*log p by positivity),
    mul_le_mul_of_nonneg_right (factor_sq η) (show 0≤log p*√(log p) by positivity)]

theorem negligible (n p:ℕ) (nn:1≤(n:ℝ)) (np:(n:ℝ)≤p) (pp:4≤(p:ℝ))
    (lp:1≤log p) (lo:log p≤t^2):
    p*((2*(n:ℝ)+3)*exp (-8*t^2))≤sharpScale n p/2 ∧
    2*exp (-3*log p)≤sharpScale n p/2:=by
  have nz:=zero_lt_one.trans_le nn
  have pz:=nz.trans_le np
  have b:1/(p:ℝ)≤sharpScale n p:=(one_div_le_one_div_of_le nz np).trans
    (div_le_div_of_nonneg_right (one_le_pow₀ lp) nz.le)
  have v:2*exp (-3*log p)≤sharpScale n p/2:=by
    apply le_trans _ (div_le_div_of_nonneg_right b (by norm_num:0≤(2:ℝ)))
    rw [neg_mul,exp_neg,show exp (3*log p)=(p:ℝ)^3 by
      simpa using (exp_nat_mul (log p) 3).trans (congrArg (fun x:ℝ=>x^3) (exp_log pz))]
    rw [inv_eq_one_div,←mul_div_assoc,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (show 4≤(p:ℝ)^2 by nlinarith) pz.le]
  refine ⟨le_trans ?_ v,v⟩
  have c:exp (-8*t^2)≤exp (-3*log p)/(p:ℝ)^3:=by
    rw [show (p:ℝ)^3=exp (3*log p) by
      simpa using ((exp_nat_mul (log p) 3).trans (congrArg (fun x:ℝ=>x^3) (exp_log pz))).symm,
      ←exp_sub]
    exact exp_le_exp.mpr (by linarith)
  have d:2*(n:ℝ)+3≤2*(p:ℝ)^2:=by nlinarith
  rw [←mul_assoc]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left d pz.le) c (exp_nonneg _) (by positivity)).trans_eq
  field_simp;ring

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 9. The observed event and the random cutoff on one array -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

structure Window (n p:ℕ) (B K η t:ℝ) : Prop where
  safe : Leverage.Safe n p B K η t
  lo : log p≤t^2
  hi : t^2≤3*log p
  lg : 2048*(coef B)^2*K*t^8≤n
  big : 128*K*t^2≤n

def coeff (B K η:ℝ) := ScaleMix.budget B K η + factor η

theorem central [NeZero n] [NeZero p] (s:Rows n p) (sc:scales s K) (h:matching ν B) (kp:1≤K)
    (ep:0<η) (eu:η≤1) (ha:a∈Icc η (1-η)) (np:n≤p) (pp:4≤(p:ℝ)) (lp:1≤log p)
    (cen:∀t,referenceCDF p t∈Icc (η/2) (1-η/2)→Window n p B K (η/2) t)
    (tiny:coeff B K (η/2)*error n p≤η/2):
    |delta s ν a|≤3*coeff B K (η/2)*error n p:=by
  let c:=ScaleMix.budget B K (η/2)
  let e:=factor (η/2)*error n p
  let d:=coeff B K (η/2)*error n p
  have ep':=half_pos ep
  have eu':η/2≤1:=by linarith
  have cp:0<c:=budget_pos B kp ep' eu'
  have nn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:0<sharpScale n p:=div_pos (sq_pos_of_pos (zero_lt_one.trans_le lp)) (zero_lt_one.trans_le nn)
  have hp:=error_dom n p
  have rp:=sp.trans_le hp
  have pe:=hp.trans (le_mul_of_one_le_left rp.le (factor_one (η/2)))
  change sharpScale n p≤e at pe
  have pe':=sp.trans_le pe
  have dp:c*sharpScale n p+e≤d:=by
    unfold d coeff;rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hp cp.le) le_rfl
  have ed:e≤d:=le_trans (le_add_of_nonneg_left (mul_nonneg cp.le sp.le)) dp
  have dz:=pe'.trans_le ed
  change d≤η/2 at tiny
  have tail (t:ℝ) (w:Window n p B K (η/2) t):(profile s).real (dev s ν t e)≤e:=by
    have tp:0<t:=by nlinarith [w.safe.nn,w.safe.xp]
    have pp':0<(p:ℝ):=by linarith
    have minor:=negligible n p nn (Nat.cast_le.mpr np) pp lp w.lo
    have cut:=div_le_div_of_nonneg_right pe (by norm_num:0≤(2:ℝ))
    exact Leverage.deviation kp sc tp w.safe.xp h w.big w.lg (zero_lt_one.trans_le lp) pe'
      (by linarith) (small_charge n p tp lp pp' w.hi w.safe.den)
      (minor.1.trans cut) (minor.2.trans cut)
  have left:a-d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  have right:a+d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨l,L⟩:=(central_reference (p:=p) ep).hits _ left
  obtain ⟨r,R⟩:=(central_reference (p:=p) ep).hits _ right
  have sl:=cen l (L.symm ▸ left)
  have sr:=cen r (R.symm ▸ right)
  obtain ⟨u,v⟩:=Leverage.both_means s sc sl.safe kp h ep' eu'
  obtain ⟨w,y⟩:=Leverage.both_means s sc sr.safe kp h ep' eu'
  rw [L] at u v
  rw [R] at w y
  rw [mul_assoc]
  change |delta s ν a|≤3*d
  apply le_trans _ (show 3*d-2*e+2*e≤3*d by linarith)
  apply bracket s _ _ _ _ (tail l sl) (tail r sr)
  all_goals unfold c at dp;linarith only [ed,dp,(abs_le.mp u).1,(abs_le.mp v).2,(abs_le.mp w).2,(abs_le.mp y).1]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 10. Uniform central radii throughout each polynomial range -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube
variable {N P:ℕ→ℕ} {k:ℕ}

theorem log_power_limit (nt:Tendsto N atTop atTop) (lo:∀i,N i≤P i)
    (hi:∀i,P i≤N i^k) (m:ℕ):
    Tendsto (fun i=> (Cone.size P i)^m/(N i:ℝ)) atTop (𝓝 0):=by
  have n0:Tendsto (fun i=>(N i:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp nt
  have b:=((tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero).comp n0).const_mul ((k:ℝ)^m)
  simp only [Function.comp_def,one_mul,add_zero,mul_zero] at b
  apply squeeze_zero' _ _ b
  · filter_upwards [n0.eventually (eventually_ge_atTop 1)] with i nn
    have lp:0≤Cone.size P i:=log_nonneg (nn.trans (Nat.cast_le.mpr (lo i)))
    positivity
  filter_upwards [n0.eventually (eventually_ge_atTop 1)] with i nn
  have pp:1≤(P i:ℝ):=nn.trans (Nat.cast_le.mpr (lo i))
  have u:log (P i)≤(k:ℝ)*log (N i):=by
    rw [←log_pow]
    exact log_le_log (zero_lt_one.trans_le pp) (by exact_mod_cast hi i)
  rw [←mul_div_assoc,←mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (log_nonneg pp) u _) (by positivity)

theorem window_limit {T:ℕ→ℝ} (B:ℝ) (kp:1≤K) (ep:0<η) (ha:a∈Icc η (1-η))
    (nt:Tendsto N atTop atTop) (lo:∀i,N i≤P i) (hi:∀i,P i≤N i^k)
    (lim:Tendsto (fun i=>referenceCDF (P i) (T i)) atTop (𝓝 a)):
    ∀ᶠ i in atTop, Window (N i) (P i) B K η (T i):=by
  have ap:=ep.trans_le ha.1
  have au:=ha.2.trans_lt (by linarith:1-η<1)
  have hl:1≤height B K:=(ScaleMix.constants B kp).2.2.1
  have hz:0<height B K:=by linarith
  have le:∀ᶠ i in atTop,(N i:ℝ)≤P i:=Eventually.of_forall fun i=>Nat.cast_le.mpr (lo i)
  have sm:Tendsto (scale N P) atTop (𝓝 0):=log_power_limit nt lo hi 2
  obtain ⟨nn,u⟩:=reference_regime nt le sm ap au lim
  have z:=sm.const_mul (1000*(9*height B K))
  have z1:=(log_power_limit nt lo hi 1).const_mul (128*K*3)
  have z4:=(log_power_limit nt lo hi 4).const_mul (2048*(coef B)^2*K*3^4)
  rw [mul_zero] at z z1 z4
  filter_upwards [nn,u.radius.eventually (lt_mem_nhds (by norm_num:(1:ℝ)<2)),
    u.radius.eventually (gt_mem_nhds (by norm_num:(2:ℝ)<3)),
    u.rare.eventually (gt_mem_nhds zero_lt_one),u.density.eventually (gt_mem_nhds (lt_add_one _)),
    z.eventually (gt_mem_nhds zero_lt_one),z1.eventually (gt_mem_nhds zero_lt_one),
    z4.eventually (gt_mem_nhds zero_lt_one),u.n_top.eventually (eventually_gt_atTop 0),
    u.log_top.eventually (eventually_ge_atTop 1)] with i nn lo hi rare den small h1 h4 np lp
  have lz:=zero_lt_one.trans_le lp
  have sp:0<scale N P i:=div_pos (sq_pos_of_pos lz) np
  have xl : Cone.size P i≤(T i)^2:=by simpa using ((lt_div_iff₀ lz).mp lo).le
  have xu : (T i)^2≤3*Cone.size P i:=((div_lt_iff₀ lz).mp hi).le
  have cost : toll (N i) ((T i)^2) (height B K)≤9*height B K*scale N P i:=by
    have m:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) xu 2) hz.le
    apply (div_le_div_of_nonneg_right m np.le).trans_eq
    change _=9*height B K*((Cone.size P i)^2/(N i:ℝ))
    ring
  refine ⟨⟨nn,lp.trans xl,by linarith,?_,?_,cost⟩,xl,xu,?_,?_⟩
  · have lg:=log_le_log (one_div_pos.mpr ap) (one_div_le_one_div_of_le ep ha.1)
    have j:=log_pos ((one_lt_div ap).mpr au)
    unfold ceilingJ;linarith
  · apply ((div_lt_one sp).mp rare).le.trans
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ lz.le xl 2).trans (le_mul_of_one_le_left (sq_nonneg _) hl)) np.le
  · rw [←mul_div_assoc,div_lt_one np] at h4
    have k0:=zero_le_one.trans kp
    linarith only [h4,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) xu 4)
      (show 0≤2048*(coef B)^2*K by positivity)]
  · rw [pow_one,←mul_div_assoc,div_lt_one np] at h1
    linarith only [h1,mul_le_mul_of_nonneg_left xu (zero_le_one.trans kp)]

theorem uniform_window (k:ℕ) (B:ℝ) (kp:1≤K) (ep:0<η):
    ∃N:ℕ,∀n p:ℕ,N≤n→n≤p→p≤n^k→
      ∀t:ℝ,referenceCDF p t∈Icc η (1-η)→Window n p B K η t:=by
  by_contra! bad
  choose N P r using bad
  choose T ha err using fun i=>(r i).2.2.2
  obtain ⟨a,ha0,φ,mono,lim⟩:=isCompact_Icc.tendsto_subseq (x:=fun i=>referenceCDF (P i) (T i)) ha
  have nt:Tendsto N atTop atTop:=tendsto_atTop_mono (fun i=>(r i).1) tendsto_id
  obtain ⟨i,w⟩:=(window_limit (T:=T ∘ φ) (P:=P ∘ φ) (k:=k) B kp ep ha0
    (nt.comp mono.tendsto_atTop) (fun j=>(r (φ j)).2.1) (fun j=>(r (φ j)).2.2.1) lim).exists
  exact err (φ i) w

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 11. A finite-sample coverage theorem for all p at least n -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open EmpiricalCube

theorem rate_floor (n p:ℕ) [NeZero n] [NeZero p]:
    1/(n:ℝ)≤rate n p ∧ bandRemainder n p≤rate n p:=by
  have h:bandRemainder n p≤rate n p:=le_add_of_nonneg_right (sqrt_nonneg _)
  exact ⟨(lower_band n p).1.trans h,h⟩

theorem deterministic (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η≤1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p], n≤p→
    ∀s:Rows n p,scales s K→∀a∈Icc η (1-η),|delta s ν a|≤C*rate n p:=by
  obtain ⟨k,C,cp,high⟩:=ScaleMix.deterministic h kp ep eu
  obtain ⟨m,window⟩:=Leverage.uniform_window (k+1) B kp (half_pos ep)
  let c:=coeff B K (η/2)
  have cz:0<c:=add_pos (budget_pos B kp (half_pos ep) (by linarith))
    (zero_lt_one.trans_le (factor_one _))
  let A:=C+(m:ℝ)+4+exp 1+3*c+c/(η/2)
  have ca:C≤A:=by unfold A;linarith [exp_pos 1,show 0<c/(η/2) by positivity,Nat.cast_nonneg (α:=ℝ) m]
  have az:=cp.trans_le ca
  have ce:0<c/(η/2):=by positivity
  refine ⟨A,az,?_⟩
  intro n p hn hp np s sc a ha
  have nz:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pos:0<rate n p:=(one_div_pos.mpr nz).trans_le (rate_floor n p).1
  have unit:|delta s ν a|≤1:=unit_dist ⟨measureReal_nonneg,measureReal_le_one⟩
    ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩
  have trivial (small:(n:ℝ)≤A):|delta s ν a|≤A*rate n p:=by
    apply unit.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (rate_floor n p).1 az.le)
    rw [←mul_div_assoc,le_div_iff₀ nz];linarith
  by_cases grow:n^(k+1)≤p
  · exact (high n p grow s sc a ha).trans ((mul_le_mul_of_nonneg_left (rate_floor n p).2 cp.le).trans
      (mul_le_mul_of_nonneg_right ca pos.le))
  by_cases big:(m:ℝ)+4+exp 1≤n
  · have nn:m≤n:=by exact_mod_cast (show (m:ℝ)≤n by linarith [exp_pos 1])
    have nr:(n:ℝ)≤p:=Nat.cast_le.mpr np
    have pp:4≤(p:ℝ):=by linarith [exp_pos 1,Nat.cast_nonneg (α:=ℝ) m]
    have lp:1≤log p:=(le_log_iff_exp_le (nz.trans_le nr)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    by_cases tiny:c*error n p≤η/2
    · have ca':3*c≤A:=by unfold A;linarith [exp_pos 1,Nat.cast_nonneg (α:=ℝ) m]
      exact (Leverage.central s sc h kp ep (by linarith) ha np pp lp
        (window n p nn np (le_of_not_ge grow)) tiny).trans
        ((mul_le_mul_of_nonneg_left (error_rate n p) (by positivity:0≤3*c)).trans
        (mul_le_mul_of_nonneg_right ca' pos.le))
    have cb:c/(η/2)≤A:=le_add_of_nonneg_left (by positivity)
    apply unit.trans
    apply le_trans _ (mul_le_mul_of_nonneg_right cb pos.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ep)]
    linarith only [mul_le_mul_of_nonneg_left (error_rate n p) cz.le,not_le.mp tiny]
  apply trivial
  unfold A;linarith

theorem mixture (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n≤p→
      ∀Q:RowLaw p,(∀ᵐs ∂(Q:Measure (Vec p)),Range s K)→
      uniformError (ScaleMix.mix Q) (wildSingle (n:=n) ν .absolute) η ≤ C*rate n p:=by
  obtain ⟨C,cp,est⟩:=Leverage.deterministic h kp ep eu.le
  refine ⟨C,cp,?_⟩
  intro n p hn hp grow Q q
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  apply (uniform_iff ep eu (ScaleMix.mix Q)).mpr
  intro a ha
  obtain ⟨fi,eq⟩:=mix_error Q n (ep.trans_le ha.1) (ha.2.trans_lt (by linarith:1-η<1)) ν
  rw [eq,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae fi.norm (integrable_const (C*rate n p)) ?_).trans_eq
  · rw [integral_const,measureReal_univ_eq_one,one_smul]
  filter_upwards [scale_support Q n q] with s hs
  rw [Real.norm_eq_abs]; exact est n p grow s hs a ha

theorem all_large (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n≤p→
      ∀P:RowLaw p,Family P K→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*rate n p:=by
  obtain ⟨C,cp,est⟩:=mixture h kp ep eu
  refine ⟨C,cp,?_⟩
  rintro n p hn hp grow _ ⟨Q,d,hd,q,rfl⟩
  apply (uniform_iff ep eu _).mpr
  intro a ha
  rw [signedError_scale ν n (ScaleMix.mix Q) d hd (ep.trans_le ha.1) (ha.2.trans_lt (by linarith:1-η<1))]
  exact (uniform_iff ep eu _).mp (est n p grow Q q) a ha

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 12. Explicit ranges for the quadratic and relaxed bounds -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

def enough (n p:ℕ) (g:ℝ):Prop:=
  (n:ℝ)^2≤p*(ell p)^2*√(ell p)*g^2

theorem noise_bound (n p:ℕ) [NeZero n] [NeZero p] {g:ℝ} (gn:0≤g) (dim:enough n p g):
    noise p≤(ell p)^2*g/n:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have pp':=zero_lt_one.trans_le pp
  have ln:=log_nonneg pp
  have lp:0≤ell p:=by unfold ell;positivity
  have le:log p≤ell p:=le_add_of_nonneg_left zero_le_one
  unfold noise
  rw [sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  rw [div_pow,div_le_div_iff₀ pp' (by positivity)]
  have b:=mul_le_mul le (sqrt_le_sqrt le) (sqrt_nonneg _) lp
  apply (mul_le_mul b dim (sq_nonneg _) (mul_nonneg lp (sqrt_nonneg _))).trans_eq
  rw [show ell p*√(ell p)*(p*ell p^2*√(ell p)*g^2)=p*(ell p)^3*(√(ell p))^2*g^2 by ring,
    sq_sqrt lp];ring

theorem band (n p:ℕ) [NeZero n] [NeZero p] (dim:enough n p 1):
    rate n p≤2*bandRemainder n p:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have p1:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have le:ell p≤bandLog n p:=by
    unfold ell bandLog
    rw [log_mul (by positivity) (by positivity)]
    linarith [log_nonneg n1]
  have ep:0≤ell p:=add_nonneg zero_le_one (log_nonneg p1)
  have b:=noise_bound n p zero_le_one dim
  rw [mul_one] at b
  rw [rate,two_mul]
  exact add_le_add le_rfl (b.trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ ep le 2) (Nat.cast_nonneg _)))

theorem relaxed_bound (n p:ℕ) [NeZero n] [NeZero p] (dim:enough n p ((1+log n)^5)):
    rate n p≤5*relaxed n p:=by
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have p1:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have ep:0≤ell p:=add_nonneg zero_le_one (log_nonneg p1)
  have b:=noise_bound n p (pow_nonneg (add_nonneg zero_le_one (log_nonneg n1)) 5) dim
  have v:noise p≤relaxed n p:=b.trans (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left (pow_nonneg ep 3)) (Nat.cast_nonneg _))
  rw [rate]
  linarith only [v,ShortBand.relaxed_dominates n p]

theorem quadratic (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n≤p→enough n p 1→
      ∀P:RowLaw p,Family P K→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*bandRemainder n p:=by
  obtain ⟨C,cp,est⟩:=all_large h kp ep eu
  refine ⟨C*2,by positivity,?_⟩
  intro n p hn hp np dim P fam
  rw [mul_assoc]
  exact (est n p np P fam).trans (mul_le_mul_of_nonneg_left (band n p dim) cp.le)

theorem at_square (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n^2≤p→
      ∀P:RowLaw p,Family P K→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*bandRemainder n p:=by
  obtain ⟨C,cp,est⟩:=Leverage.quadratic h kp ep eu
  refine ⟨C,cp,?_⟩
  intro n p hn hp dim P fam
  have np:n≤p:=(Nat.le_self_pow (by decide:2≠0) n).trans dim
  have pl:1≤ell p:=le_add_of_nonneg_right (log_nonneg (by exact_mod_cast NeZero.pos p))
  apply est n p np _ P fam
  unfold enough
  rw [one_pow,mul_one]
  apply (show (n:ℝ)^2≤p by exact_mod_cast dim).trans
  rw [mul_assoc]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ pl) (Real.one_le_sqrt.mpr pl))

theorem logarithmic (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n≤p→enough n p ((1+log n)^5)→
      ∀P:RowLaw p,Family P K→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*relaxed n p:=by
  obtain ⟨C,cp,est⟩:=all_large h kp ep eu
  refine ⟨C*5,by positivity,?_⟩
  intro n p hn hp np dim P fam
  rw [mul_assoc]
  exact (est n p np P fam).trans (mul_le_mul_of_nonneg_left (relaxed_bound n p dim) cp.le)

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 13. Exponential change of scale for the row contributions -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

variable {M r L:ℝ}

def strength (L r:ℝ):=log (1/r)/(2*L)
theorem power_discount (l1:1≤L) (rp:0<r) (ru:r≤1):
    0≤strength L r ∧
    r*((1+strength L r)*exp ((1+strength L r)*L)) ≤ exp L ∧
    ∀x:ℝ,exp x≤exp (8*L)+r^4*exp ((1+strength L r)*x):=by
  let s:=strength L r
  have lp:=zero_lt_one.trans_le l1
  have sn:0≤s:=div_nonneg (log_nonneg ((one_le_div rp).mpr ru)) (by positivity)
  have e:2*(s*L)=log (1/r):=by unfold s strength;field_simp;ring
  have ee:exp (s*L)*exp (s*L)=1/r:=by rw [←exp_add,←two_mul,e,exp_log (by positivity)]
  refine ⟨sn,?_,?_⟩
  · have q:1+s≤exp (s*L):=(show 1+s≤s*L+1 by nlinarith).trans (add_one_le_exp _)
    change r*((1+s)*exp ((1+s)*L))≤_
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right q (exp_nonneg _)) rp.le).trans_eq
    rw [add_mul,one_mul,exp_add,show r*(exp (s*L)*(exp L*exp (s*L)))=
        r*(exp (s*L)*exp (s*L))*exp L by ring,ee];field_simp
  intro x
  change exp x≤exp (8*L)+r^4*exp ((1+s)*x)
  rcases le_total x (8*L) with b|b
  · exact le_add_of_le_of_nonneg (exp_le_exp.mpr b) (by positivity)
  apply le_add_of_nonneg_of_le (exp_nonneg _)
  have q:exp (4*log (1/r)+x)≤exp ((1+s)*x):=by
    apply exp_le_exp.mpr
    linarith only [e,mul_le_mul_of_nonneg_left b sn]
  apply le_trans _ (mul_le_mul_of_nonneg_left q (pow_nonneg rp.le 4))
  rw [exp_add,show exp (4*log (1/r))=(1/r)^4 by
    simpa using (exp_nat_mul (log (1/r)) 4).trans
      (congrArg (fun y:ℝ=>y^4) (exp_log (by positivity:0<1/r)))]
  field_simp

theorem exponential_budget {Ω:Type*} [MeasurableSpace Ω] (Q:ProbabilityMeasure Ω)
    (f:Ω→ℝ) (fm:Measurable f) (lo:∀x,0≤f x) (hi:∀x,|f x|≤L)
    (n:ℕ) (lp:1≤L) (rp:0<r) (ru:r≤1) (budget:(n:ℝ)*(∫x,f x ∂(Q:Measure Ω))≤M*r):
    let a:=1+strength L r
    let U:=fun z:Fin n→Ω=>exp (a*∑i,f (z i))
    Integrable U (Measure.pi fun _=>(Q:Measure Ω)) ∧
    (∫z,U z ∂Measure.pi fun _=>(Q:Measure Ω))≤exp (M*exp L):=by
  intro a U
  let μ:Measure Ω:=Q
  let V:=fun x=>exp (a*f x)
  have z:=power_discount lp rp ru
  have ap:0<a:=by unfold a;linarith [z.1]
  have fi:=OrdinaryWildThreeHalves.int_bdd μ fm hi
  have ub(x):V x≤exp (a*L):=exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hi x)) ap.le)
  have vi:Integrable V μ:=OrdinaryWildThreeHalves.int_bdd μ
    (fm.const_mul _).exp (fun x=>by rw [abs_of_pos (exp_pos _)];exact ub x)
  have h(x):V x≤1+(a*exp (a*L))*f x:=by
    have v:=mul_le_mul_of_nonneg_right (add_one_le_exp (-(a*f x))) (exp_nonneg (a*f x))
    rw [←exp_add,neg_add_cancel,exp_zero] at v
    have q:=mul_le_mul_of_nonneg_left (ub x) (mul_nonneg ap.le (lo x))
    unfold V at *
    linarith only [v,q]
  have lin:=integral_mono vi ((integrable_const (1:ℝ)).add (fi.const_mul _)) h
  simp only [Pi.add_apply] at lin
  rw [integral_add (integrable_const _) (fi.const_mul _),integral_const_mul,integral_const,
    measureReal_univ_eq_one,one_smul] at lin
  have d:0≤(∫x,f x ∂μ):=integral_nonneg lo
  change (n:ℝ)*(∫x,f x ∂μ)≤M*r at budget
  have mn:0≤M:=nonneg_of_mul_nonneg_left ((mul_nonneg (Nat.cast_nonneg _) d).trans budget) rp
  have Vpos:0<(∫x,V x ∂μ):=integral_exp_pos vi
  have eq:(∫z,U z ∂Measure.pi fun _=>(Q:Measure Ω))=(∫x,V x ∂μ)^n:=by
    have key(z:Fin n→Ω):U z=∏i,V (z i):=by unfold U V;rw [Finset.mul_sum,Real.exp_sum]
    simp_rw [key]
    have prod:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>Ω) (fun _=>V)
      (fun _=>⟨μ⟩) (fun _=>inferInstanceAs (SigmaFinite μ))
    apply prod.trans; simp
  constructor
  · by_contra ne
    rw [integral_undef ne] at eq
    exact (pow_pos Vpos n).ne eq
  rw [eq]
  rw [add_comm] at lin
  have e:=lin.trans (add_one_le_exp _)
  apply (pow_le_pow_left₀ Vpos.le e n).trans
  rw [←exp_nat_mul]
  apply exp_le_exp.mpr
  have b:=mul_le_mul_of_nonneg_right budget (show 0≤a*exp (a*L) by positivity)
  have w:r*(a*exp (a*L))≤exp L:=z.2.1
  linarith only [b,mul_le_mul_of_nonneg_left w mn]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 14. A two-sided fitted Mills inequality with the actual sample mean -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}

theorem score_mills [NeZero n] (cn:0≤C) (m:BoundedDesignMills ν δ C) (x:Line n)
    (one:1≤t) (nest:H₀≤H)
    (gram:(n:ℝ)/2*(1+(avg x)^2)≤∑i∈boundedRows x H₀,(x i-avg x)^2)
    (cap:(1+t)*((2/√n)*(1+H))≤δ):
    let b:=4*C*(1+t)^3*(2/√n)^3
    (weights ν n).real {w|t≤score w x}≤
      4*(1+C)*exp (-t^2/2)/(1+t)*exp (∑i,millsRow b H (x i)):=by
  intro b
  have l:=ordinary_fitted_mills_from_design ν cn m x (avg x) one nest gram cap
  have rev:(n:ℝ)/2*(1+(-avg x)^2)≤
      ∑i∈boundedRows (-x) H₀,((-x) i- -avg x)^2:=by
    have eq:boundedRows (-x) H₀=boundedRows x H₀:=by simp [boundedRows]
    rw [eq,neg_sq]
    apply gram.trans_eq;apply Finset.sum_congr rfl;intro i _;rw [Pi.neg_apply];ring
  have u:=ordinary_fitted_mills_from_design ν cn m (-x) (-avg x) one nest rev cap
  have flip(i):millsRow b H ((-x) i)=millsRow b H (x i):=by simp [millsRow]
  dsimp only at l u
  have sub:{w : Line n | t≤score w x}⊆
      {w | t≤partialSN Finset.univ (fun i=>w i*(x i-avg x))} ∪
      {w | t≤partialSN Finset.univ (fun i=>w i*((-x) i- -avg x))}:=by
    intro w hw
    let y:=fun i=>w i*(x i-avg x)
    change t≤|partialSN Finset.univ y| at hw
    rcases le_abs.mp hw with j|j
    · exact Or.inl j
    right
    have eq(i):w i*((-x) i- -avg x)= -(y i):=by simp only [Pi.neg_apply,y];ring
    simp only [mem_setOf_eq,eq,partialSN,Finset.sum_neg_distrib,neg_sq,neg_div]
    exact j
  apply ((measureReal_mono (μ:=weights ν n) sub).trans
    ((measureReal_union_le ..).trans (add_le_add l u))).trans_eq
  unfold b at flip ⊢
  simp_rw [flip]
  ring

theorem mark_cost {v s:ℝ} (vp:0<v) (s1:1≤s) (ap:0<α) (_cp:0≤C) (mn:0≤M)
    (small:s^3/v≤1):
    let H:=α*v/s
    let b:=4*C*s^3*(2/v)^3
    v^2*(2*M/H^4+b*(2+M))≤(2*M/α^4+32*C*(2+M))*(s^3/v):=by
  intro H b
  have sp:=zero_lt_one.trans_le s1
  have a:s≤v:=by
    have u:=pow_le_pow_right₀ s1 (show 1≤3 by decide)
    rw [pow_one] at u
    exact u.trans ((div_le_one vp).mp small)
  have s4:s^4/v^2≤s^3/v:=by
    apply le_trans (b:=(s^3/v)*(s/v))
    · exact le_of_eq (by ring)
    exact mul_le_of_le_one_right (by positivity) ((div_le_one vp).mpr a)
  have eq:v^2*(2*M/H^4+b*(2+M))=(2*M/α^4)*(s^4/v^2)+32*C*(s^3/v)*(2+M):=by
    unfold H b;field_simp;ring
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left s4 (show 0≤2*M/α^4 by positivity)]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 15. Simultaneous estimates over arbitrary subsets -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}

def colPrice (ν:ProbabilityMeasure ℝ) (t:ℝ) (x:Rows n p) (j:Fin p):=
  (weights ν n).real {w | t≤score w (ScaleMix.column x j)}

def adaptive (ν:ProbabilityMeasure ℝ) (t A d:ℝ) (x:Rows n p):Prop:=
  ∀J:Finset (Fin p), (∑j∈J,colPrice ν t x j)≤A*((J.card:ℝ)/p+d)

theorem aggregate [NeZero p] (x:Rows n p) (lp:1≤L) (rp:0<r) (ru:r≤1)
    {h G:ℝ} (hn:0≤h) (gn:0≤G) (cap:(p:ℝ)*h≤G) (f:Fin p→ℝ)
    (each:∀j,colPrice ν t x j≤h*exp (f j))
    (small:r^2*(∑j,exp ((1+strength L r)*f j))≤p):
    adaptive ν t (G*exp (8*L)) (r^2) x:=by
  intro J
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let V:=fun j=>exp ((1+strength L r)*f j)
  have sub:(∑j∈J,V j)≤∑j,V j:=Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _=>exp_nonneg _)
  have bd:r^4*(∑j∈J,V j)≤r^2*(p:ℝ):=by
    rw [show (4:ℕ)=2+2 by decide,pow_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left sub (sq_nonneg r)).trans small) (sq_nonneg _)
  have q:(∑j∈J,colPrice ν t x j)≤∑j∈J,h*(exp (8*L)+r^4*V j):=
    Finset.sum_le_sum fun j _=>(each j).trans
      (mul_le_mul_of_nonneg_left ((power_discount lp rp ru).2.2 (f j)) hn)
  rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,←Finset.mul_sum] at q
  have e:1≤exp (8*L):=one_le_exp (by linarith)
  apply q.trans
  apply le_of_mul_le_mul_left _ pp
  rw [←mul_assoc]
  apply (mul_le_mul cap (add_le_add le_rfl bd) (by unfold V;positivity) gn).trans
  have b:=le_mul_of_one_le_left (show 0≤G*r^2*p by positivity) e
  rw [show (p:ℝ)*(G*exp (8*L)*(J.card/p+r^2))=
      G*((J.card:ℝ)*exp (8*L))+exp (8*L)*(G*r^2*p) by field_simp;ring]
  linarith only [b]

theorem markov [NeZero p] (P:RowLaw p) (r Z:ℝ) (U:Fin p→Rows n p→ℝ)
    (um:∀j,Measurable (U j)) (un:∀j x,0≤U j x)
    (each:∀j,Integrable (U j) (sample P n) ∧ (∫x,U j x ∂sample P n)≤Z):
    (sample P n).real {x|(p:ℝ)<r^2*(∑j,U j x)}≤Z*r^2:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let S:={x|(p:ℝ)<r^2*(∑j,U j x)}
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have si:Integrable (fun x=>∑j,U j x) μ:=integrable_finset_sum _ fun j _=>(each j).1
  have m:MeasurableSet S:=by
    exact measurableSet_lt measurable_const (Measurable.const_mul
      (Finset.measurable_sum _ fun j _=>um j) _)
  have q:(∫x,S.indicator (fun _=>(p:ℝ)) x ∂μ)≤∫x,r^2*(∑j,U j x) ∂μ:=by
    apply integral_mono ((integrable_const _).indicator m) (si.const_mul _)
    intro x
    by_cases b:x∈S
    · rw [indicator_of_mem b];exact le_of_lt b
    rw [indicator_of_not_mem b]
    exact mul_nonneg (sq_nonneg r) (Finset.sum_nonneg fun j _=>un j x)
  rw [integral_indicator m,setIntegral_const,smul_eq_mul,integral_const_mul,
    integral_finset_sum _ (fun j _=>(each j).1)] at q
  have b:(∑j,∫x,U j x ∂μ)≤p*Z:=by
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) (fun j _=>(each j).2)
  apply le_of_mul_le_mul_right _ pp
  exact (q.trans (mul_le_mul_of_nonneg_left b (sq_nonneg _))).trans_eq (by ring)

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 16. Charging the exceptional columns to one probability bound -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}

theorem simultaneous [NeZero n] [NeZero p] (m:BoundedDesignMills ν δ C) (cn:0≤C)
    (data:dataClass P M κ K) (one:1≤t) (ho:1≤H₀) (nest:H₀≤H)
    (loss:M/H₀^2≤1/8) (cap:(1+t)*(2/√n*(1+H))≤δ)
    (lp:1≤L) (rp:0<r) (ru:r≤1) {G V:ℝ} (gn:0≤G)
    (mass:(p:ℝ)*(4*(1+C)*exp (-t^2/2)/(1+t))≤G)
    (ex:(p:ℝ)*(6*exp (-(n:ℝ)*(1/8:ℝ)^2/(16*(H₀^2)^2)))≤6*r^2)
    (eq:b=4*C*(1+t)^3*(2/√n)^3) (ub:max 2 (b*(1+H^3))≤L)
    (mean:(n:ℝ)*(2*M/H^4+b*(2+M))≤V*r):
    (sample P n).real {x | ¬adaptive ν t (G*exp (8*L)) (r^2) x}≤
      (6+exp (V*exp L))*r^2:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let f:=fun (j:Fin p) (y:Vec p)=>millsRow b H (y j)
  let T:=fun (x:Rows n p) (j:Fin p)=>∑i,f j (x i)
  let U:=fun j (x:Rows n p)=>exp ((1+strength L r)*T x j)
  let F:={x:Rows n p|(p:ℝ)<r^2*(∑j,U j x)}
  let E:=⋃j,centerGramBad (n:=n) P j H₀
  have t0:=zero_lt_one.trans_le one
  have hp:=zero_lt_one.trans_le (ho.trans nest)
  have bn:0≤b:=by rw [eq];positivity
  have fm(j):Measurable (f j):=(millsRow_measurable _ _).comp (measurable_pi_apply _)
  have um(j):Measurable (U j):= (Measurable.const_mul (Finset.measurable_sum _
    (fun i _=>(fm j).comp (measurable_pi_apply i))) _).exp
  have f0(j y):0≤f j y:=(millsRow_bounded bn hp.le _).1
  have fl(j y):|f j y|≤L:=(millsRow_bounded bn hp.le _).2.trans ub
  have budget(j):(n:ℝ)*(∫y,f j y ∂(P:Measure (Vec p)))≤V*r:=
    (mul_le_mul_of_nonneg_left (millsRow_mean P j (data.1 j).2.2.1 (data.1 j).2.2.2 bn hp)
      (Nat.cast_nonneg _)).trans mean
  have fmom:μ.real F≤exp (V*exp L)*r^2:=markov P r _ U um (fun j x=>exp_nonneg _)
    (fun j=>exponential_budget P (f j) (fm j) (f0 j) (fl j) n lp rp ru (budget j))
  have emom:μ.real E≤6*r^2:=by
    apply le_trans _ ex
    apply (measureReal_iUnion_fintype_le _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s:=Finset.univ) fun j _=>centerGramBad_prob (n:=n) P j ho
  rw [add_mul]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add emom fmom))
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  by_contra bad
  apply hx
  have ok:r^2*(∑j,U j x)≤p:=not_lt.mp fun b=>bad (Or.inr b)
  apply aggregate x lp rp ru (by positivity) gn mass (T x) _ ok
  intro j
  have good:x∉centerGramBad P j H₀:=fun h=>bad (Or.inl (mem_iUnion.mpr ⟨j,h⟩))
  have g:=centerGram_good P j ho loss data x good (avg (ScaleMix.column x j))
  unfold T f
  rw [eq]
  exact score_mills cn m (ScaleMix.column x j) one nest g cap

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 17. Fitted column probabilities at a deterministic lower level -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}

def cubic (n p:ℕ):=(bandLog n p)^3/(n:ℝ)

theorem cubic_eq (n p:ℕ) [NeZero n] [NeZero p]:
    cubic n p=(OrdinaryWildThreeHalves.rate n p)^2:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  rw [rate_squared,cubic,bandLog,log_mul np.ne' pp.ne',logSize,add_assoc]

theorem envelope (wt:matching ν B) (mn:0≤M) (bn:0≤b):
    ∃A C:ℝ,0<A ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],∀P:RowLaw p,
    ∀κ K:ℝ,dataClass P M κ K→
    (sample P n).real {x | ¬adaptive ν (lowerEnvelope p b) A (cubic n p) x}≤C*cubic n p:=by
  obtain ⟨δ,C,dp,cn,m⟩:=bounded_design_mills_ordinary (le_max_left 1 B)
  have mills:BoundedDesignMills ν δ C:=m ν
    ⟨wt.2.2.1,wt.2.2.2.1,wt.2.1.mono fun _ h=>h.trans (le_max_right ..)⟩
  let α:=δ/8
  let H₀:=8*(1+M)
  let L:=max 2 (32*C*(1+α^3))
  let ω:ℝ:=(1/8)^2/(16*(H₀^2)^2)
  let ε:=min (1/27:ℝ) (min (α/(27*H₀)) ω)
  let V:=27*(2*M/α^4+32*C*(2+M))
  let G:=4*(1+C)*(exp (b/2)*√(b+2))
  let U:=max (6+exp (V*exp L)) (1/ε^2)
  have ap:0<α:=by unfold α;positivity
  have ho:1≤H₀:=by unfold H₀;linarith
  have hp:=zero_lt_one.trans_le ho
  have gp:0<G:=by unfold G;positivity
  have ep:0<ε:=by unfold ε ω;positivity
  have up:0<U:=(by positivity:0<1/ε^2).trans_le (le_max_right ..)
  refine ⟨G*exp (8*L),U,by positivity,up,?_⟩
  intro n p hn hpp P κ K data
  rw [cubic_eq]
  let r:=OrdinaryWildThreeHalves.rate n p
  let t:=lowerEnvelope p b
  let s:=1+t
  let v:=√(n:ℝ)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sn:=sqrt_pos.mpr np
  have v1:1≤v:=Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)
  have v2:v^2=(n:ℝ):=sq_sqrt np.le
  have rp:0<r:=div_pos (rpow_pos_of_pos (zero_lt_one.trans_le (logSize_ge_one n p)) _) sn
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  by_cases small:r≤ε
  · let H:=α*v/s
    let a:=4*C*s^3*(2/v)^3
    have shape:=lowerEnvelope_cube_budget (n:=n) (p:=p) bn
    have t1:1≤t:=shape.1
    have tp:=zero_lt_one.trans_le t1
    have s1:1≤s:=le_add_of_nonneg_right tp.le
    have q:s^3/v≤27*r:=shape.2
    have es:r≤1/27:=small.trans (min_le_left ..)
    have eα:r≤α/(27*H₀):=small.trans ((min_le_right ..).trans (min_le_left ..))
    have ew:r≤ω:=small.trans ((min_le_right ..).trans (min_le_right ..))
    have a1:s^3/v≤1:=q.trans (by linarith only [es])
    have a2:s^3/v*H₀≤α:=by
      have e:= (le_div_iff₀ (by positivity:0<(27:ℝ)*H₀)).mp eα
      linarith only [e,mul_le_mul_of_nonneg_right q hp.le]
    have pars:=fitted_mills_parameter_budget v1 s1 ap ho cn mn a1 a2
    have loss:M/H₀^2≤1/8:=by
      apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
      unfold H₀;nlinarith only [mn,sq_nonneg M]
    have ex:(p:ℝ)*(6*exp (-(n:ℝ)*(1/8:ℝ)^2/(16*(H₀^2)^2)))≤6*r^2:=by
      have g:=mul_le_mul_of_nonneg_left (exp_gram_union_budget (n:=n) (p:=p) ew) (by norm_num:0≤(6:ℝ))
      convert g using 1;unfold ω;ring
    have mass:(p:ℝ)*(4*(1+C)*exp (-t^2/2)/s)≤G:=by
      have g:=(envelope_mills_budget p bn).2
      have bound:(p:ℝ)*exp (-(t^2)/2)/s≤exp (b/2)*√(b+2):=
        (div_le_div_of_nonneg_left (by positivity) tp (by unfold s;linarith)).trans g
      convert mul_le_mul_of_nonneg_left bound (show 0≤4*(1+C) by positivity) using 1
      · ring
    have mean:(n:ℝ)*(2*M/H^4+a*(2+M))≤V*r:=by
      have z:=mark_cost sn s1 ap cn mn a1
      change v^2*(2*M/H^4+a*(2+M))≤_ at z
      rw [v2] at z
      apply z.trans
      exact (mul_le_mul_of_nonneg_left q (show 0≤2*M/α^4+32*C*(2+M) by positivity)).trans_eq
        (by unfold V;ring)
    have lp:1≤L:=le_trans (by norm_num: (1:ℝ)≤2) (le_max_left ..)
    exact (simultaneous mills cn data t1 ho (H:=H) pars.1 loss
      (pars.2.1.trans_eq (by unfold α;ring)) lp rp (by linarith) gp.le mass ex (b:=a) rfl
      pars.2.2.1 mean).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))
  apply measureReal_le_one.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (show 1/ε^2≤U from le_max_right ..) (sq_nonneg r))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  nlinarith [not_le.mp small]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 18. Changing entries and choosing coordinates after observing the data -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}

theorem colPrice_meas (ν:ProbabilityMeasure ℝ) (t:ℝ) (j:Fin p):
    Measurable (fun x:Rows n p=>colPrice ν t x j):=by
  have m:MeasurableSet {z:Rows n p×Line n | t≤score z.2 (ScaleMix.column z.1 j)}:=
    measurableSet_le measurable_const (by unfold score ScaleMix.column;fun_prop)
  exact (measurable_measure_prodMk_left (ν:=weights ν n) m).ennreal_toReal

theorem adap_m (ν:ProbabilityMeasure ℝ) (t A d:ℝ):
    MeasurableSet {x:Rows n p|¬adaptive ν t A d x}:=by
  apply MeasurableSet.compl
  change MeasurableSet {x:Rows n p|∀J:Finset (Fin p), (∑j∈J,colPrice ν t x j)≤A*((J.card:ℝ)/p+d)}
  rw [setOf_forall]
  exact MeasurableSet.iInter fun J=>measurableSet_le
    (Finset.measurable_sum _ (fun j _=>colPrice_meas ν t j)) measurable_const

theorem adaptive_price [NeZero p] {A d v:ℝ} {x y:Rows n p} (ok:adaptive ν t A d x) (tv:t≤v)
    (J:Finset (Fin p)) (same:∀j,j∉J→∀i,x i j=y i j):
    wildCDF ν v y-wildCDF ν v x≤A*((J.card:ℝ)/p+d):=by
  let μ:=weights ν n
  let E:=fun j=>{w:Line n| t≤score w (ScaleMix.column x j)}
  have sub:accepted y v⊆accepted x v ∪ ⋃j∈J,E j:=by
    intro w hw
    by_cases yes:w∈accepted x v
    · exact Or.inl yes
    right
    have no:¬∀j,score w (fun i=>x i j)≤v:=mt (passes_iff v x w).mpr yes
    obtain ⟨j,bad⟩:=not_forall.mp no
    have mem:j∈J:=by
      by_contra ng
      apply bad
      rw [show (fun i=>x i j)=(fun i=>y i j) from funext (same j ng)]
      exact (passes_iff v y w).mp hw j
    exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨mem,tv.trans (le_of_not_ge bad)⟩⟩
  rw [accepted_prob,accepted_prob,sub_le_iff_le_add']
  apply (measureReal_mono (μ:=μ) sub).trans
  exact (measureReal_union_le ..).trans (add_le_add le_rfl
    ((measureReal_biUnion_finset_le J E).trans (ok J)))

theorem changed_set (x y:Rows n p):
    ∃J:Finset (Fin p),(J.card:ℝ)≤∑i,changes (x i) (y i) ∧ ∀j,j∉J→∀i,x i j=y i j:=by
  classical
  let J:=Finset.univ.filter (fun j=>∃i,x i j≠y i j)
  refine ⟨J,?_,fun j hj i=>Classical.byContradiction fun v=>hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,v⟩)⟩
  let f:=fun j=>∑i,if x i j=y i j then (0:ℝ) else 1
  have nn(i j):0≤(if x i j=y i j then (0:ℝ) else 1):=by split<;>norm_num
  have g(j)(hj:j∈J):1≤f j:=by
    obtain ⟨i,hi⟩:=(Finset.mem_filter.mp hj).2
    have b:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>if x i j=y i j then (0:ℝ) else 1)
      (fun i _=>nn i j) (Finset.mem_univ i)
    simp only [if_neg hi] at b;exact b
  unfold changes;rw [Finset.sum_comm]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
    (fun j _ _=>Finset.sum_nonneg (fun i _=>nn i j)))
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum g

theorem uniform_adaptive (wt:matching ν B) (mn:0≤M) (kp:0<K) (ep:0<η):
    ∃A C:ℝ,0<A ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p)
      (F:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→
      (∀i j,(∑l,F i l*F j l)=correl P i j)→
      ∃E:Set (Rows n p),MeasurableSet E ∧ (sample P n).real E≤C*cubic n p ∧
      ∀x,x∉E→∀v,curve F v∈Icc η (1-η)→adaptive ν v A (cubic n p) x:=by
  let b:=centralOffset K (η/2)
  let u:=centralDimension K (η/2)
  obtain ⟨A,C,ap,cp,h⟩:=Leverage.envelope wt mn (centralOffset_nonneg K (η/2))
  refine ⟨max A u,C,ap.trans_le (le_max_left ..),cp,?_⟩
  intro n p hn hp P F data fac
  let t:=lowerEnvelope p b
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  refine ⟨{x|¬adaptive ν t A (cubic n p) x},adap_m ..,h n p P κ K data,?_⟩
  intro x hx v cv J
  have pos:0≤cubic n p:=(cubic_eq n p).symm ▸ sq_nonneg _
  by_cases big:u≤p
  · have above:=central_above_envelope P F data fac kp (half_pos ep) (central_abs F ep cv).1 big
    have tv:t≤v:=le_trans (le_sqrt_of_sq_le (show t^2≤t^2+2 by linarith)) above
    have b:adaptive ν t A (cubic n p) x:=not_not.mp hx
    apply le_trans _ ((b J).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity)))
    exact Finset.sum_le_sum fun j _=>measureReal_mono (fun w hw=>tv.trans hw)
  have bd: (∑j∈J,colPrice ν v x j)≤(J.card:ℝ):=by
    simpa using (Finset.sum_le_sum (s:=J) (fun j _=>show colPrice ν v x j≤1 from measureReal_le_one))
  apply bd.trans
  apply le_trans _ (mul_le_mul (show (p:ℝ)≤max A u from (le_of_not_ge big).trans (le_max_right ..))
    (le_add_of_nonneg_right pos) (by positivity) (ap.trans_le (le_max_left ..)).le)
  field_simp

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 19. Moving a conditional CDF under a coupling -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}

def allowance (n p:ℕ):=p*bandRemainder n p/n

def sparse (n:ℕ) (P R:RowLaw p):Prop:=
  ∃μ:Measure (Vec p × Vec p), IsProbabilityMeasure μ ∧
    MeasurePreserving Prod.fst μ (P:Measure (Vec p)) ∧
    MeasurePreserving Prod.snd μ (R:Measure (Vec p)) ∧
    ∀ᵐz ∂μ,changes z.1 z.2≤allowance n p

theorem as_coupled (h:sparse n P R):Coupled P R (allowance n p):=by
  obtain ⟨μ,i,x,y,h⟩:=h
  refine ⟨μ,i,x,y,?_⟩
  have v:Integrable (fun z:Vec p×Vec p=>changes z.1 z.2) μ:=
    (integrable_const (p:ℝ)).mono' changes_m.aestronglyMeasurable (ae_of_all μ fun z=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Information.changes_bound ..).1]
      exact (Information.changes_bound ..).2)
  apply (integral_mono_ae v (integrable_const _) h).trans_eq
  rw [integral_const,measureReal_univ_eq_one,one_smul]

theorem band_log (n p:ℕ) [NeZero n][NeZero p]:
    bandLog n p=logSize n p ∧ 1≤bandLog n p:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have eq:bandLog n p=logSize n p:=by rw [bandLog,log_mul np.ne' pp.ne',logSize,add_assoc]
  exact ⟨eq,eq.symm ▸ logSize_ge_one n p⟩

theorem cube_cost (n p:ℕ) [NeZero n][NeZero p]:
    1/(n:ℝ)≤cubic n p ∧ bandRemainder n p≤cubic n p ∧ 0<cubic n p:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have a:=div_le_div_of_nonneg_right (pow_le_pow_right₀ (band_log n p).2 (by decide:2≤3)) np.le
  have b:1/(n:ℝ)≤cubic n p:=(lower_band n p).1.trans a
  exact ⟨b,a,(one_div_pos.mpr np).trans_le b⟩

theorem sparse_shift [NeZero n][NeZero p] {v e A:ℝ} (ap:0<A) (tv:t≤v)
    (pair:sparse n P R) (aeP:(sample P n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p)
    (aeR:(sample R n).real {x|¬adaptive ν t A (cubic n p) x}≤C*cubic n p):
    (sample P n).real (devRef ν v (e+2*A*cubic n p))≤
    (sample R n).real (devRef ν v e)+2*C*cubic n p:=by
  obtain ⟨μ,i,fst,snd,small⟩:=pair
  let ξ:=Measure.pi fun _:Fin n=>μ
  letI:IsProbabilityMeasure ξ:=Measure.pi.instIsProbabilityMeasure _
  let X:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).1
  let Y:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).2
  have hx:MeasurePreserving X ξ (sample P n):=measurePreserving_pi _ _ (fun _=>fst)
  have hy:MeasurePreserving Y ξ (sample R n):=measurePreserving_pi _ _ (fun _=>snd)
  let F:={x:Rows n p|¬adaptive ν t A (cubic n p) x}
  have mf:MeasurableSet F:=adap_m ..
  have a:ξ.real (X ⁻¹' F)≤C*cubic n p:=
    (congrArg ENNReal.toReal (hx.measure_preimage mf.nullMeasurableSet)).trans_le aeP
  have b:ξ.real (Y ⁻¹' F)≤C*cubic n p:=
    (congrArg ENNReal.toReal (hy.measure_preimage mf.nullMeasurableSet)).trans_le aeR
  have d:(sample R n).real (devRef ν v e)=ξ.real (Y ⁻¹' devRef ν v e):=
    (congrArg ENNReal.toReal (hy.measure_preimage (ref_dev_m ..).nullMeasurableSet)).symm
  have d':(sample P n).real (devRef ν v (e+2*A*cubic n p))=
      ξ.real (X ⁻¹' devRef ν v (e+2*A*cubic n p)):=
    (congrArg ENNReal.toReal (hx.measure_preimage (ref_dev_m ..).nullMeasurableSet)).symm
  rw [d,d',show 2*C*cubic n p=C*cubic n p+C*cubic n p by ring]
  apply le_trans _ ((measureReal_union_le ..).trans
    (add_le_add le_rfl ((measureReal_union_le ..).trans (add_le_add a b))))
  have all:∀ᵐz ∂ξ,∀i,changes (X z i) (Y z i)≤allowance n p:=
    ae_all_iff.mpr fun i=>(Information.marginal (μ:=μ) i).quasiMeasurePreserving.ae small
  apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae _)
  filter_upwards [all] with z hz
  intro h
  by_contra ng
  have u:adaptive ν t A (cubic n p) (X z):=by
    by_contra bad;exact ng (Or.inr (Or.inl bad))
  have w:adaptive ν t A (cubic n p) (Y z):=by
    by_contra bad;exact ng (Or.inr (Or.inr bad))
  have q:|wildCDF ν v (Y z)-referenceCDF p v|<e:=lt_of_not_ge fun r=>ng (Or.inl r)
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  obtain ⟨J,jc,agree⟩:=changed_set (X z) (Y z)
  have card:(J.card:ℝ)/p≤cubic n p:=by
    apply le_trans _ (cube_cost n p).2.1
    rw [div_le_iff₀ pp]
    apply (jc.trans (Finset.sum_le_sum (fun i _=>hz i))).trans_eq
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,allowance]
    field_simp;ring
  have cap:=mul_le_mul_of_nonneg_left card ap.le
  have x:=adaptive_price u tv J agree
  have y:=adaptive_price w tv J (fun j hj i=>(agree j hj i).symm)
  change e+2*A*cubic n p≤|wildCDF ν v (X z)-referenceCDF p v| at h
  rcases le_abs.mp h with k|k <;> linarith only [k,x,y,cap,(abs_lt.mp q).1,(abs_lt.mp q).2]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 20. Comparing the observed maxima under the same coupling -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

theorem marginals (data:dataClass P M κ K):
    standardRows P ∧ momentBound P 4 M:=by
  constructor
  · intro j
    exact ⟨(data.1 j).1,by simpa only [correl,sq] using (data.1 j).2.1⟩
  intro j
  have e(x:Vec p): |x j|^(4:ℝ)=x j^4:=by
    rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast,Even.pow_abs (by decide:Even 4)]
  simp_rw [e]
  exact (data.1 j).2.2

theorem sparse_raw [NeZero n] [NeZero p] (pair:sparse n P R)
    (d:dataClass P M κ K) (f:dataClass R M κ K) (mn:0≤M) (bn:0≤b)
    (big:4≤n) (tiny:cubic n p≤1) (tv:√((lowerEnvelope p b)^2+2)≤t):
    |(sample P n).real {x|maximum .absolute x≤t}-(sample R n).real {x|maximum .absolute x≤t}|≤
      envelopeTailConstant M b*cubic n p:=by
  let u:=lowerEnvelope p b
  have up:= (envelope_mills_budget p bn).1.le
  have tp:0≤t:=(sqrt_nonneg _).trans tv
  have below:u^2+1≤t^2:=by
    have h:=pow_le_pow_left₀ (sqrt_nonneg _) tv 2
    rw [sq_sqrt (by positivity)] at h
    unfold u;linarith
  have ru:OrdinaryWildThreeHalves.rate n p≤1:=by
    rw [cubic_eq] at tiny
    nlinarith [sq_nonneg (OrdinaryWildThreeHalves.rate n p-1)]
  have diff:=Information.box_difference (marginals d).1 (marginals d).2
    (marginals f).1 (marginals f).2 (as_coupled pair) (by omega:2≤n) up tp below
  have ev:{x:Rows n p|maximum .absolute x≤t}={x|(fun j=>component x j)∈cube t}:=by
    ext x;simp only [mem_setOf_eq,cube,maximum_le_iff,coordScore]
  rw [ev]
  apply diff.trans
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have bd:0≤bandRemainder n p:=by unfold bandRemainder;positivity
  have q:=mul_le_mul_of_nonneg_left
    (scalar_envelope_sum (n:=n) (p:=p) (m:=n-1) mn bn big (by omega) ru) bd
  rw [show (n:ℝ)*allowance n p=p*bandRemainder n p by unfold allowance;field_simp]
  rw [cubic]
  rw [←(band_log n p).1] at q
  apply le_trans (b:=bandRemainder n p*(envelopeTailConstant M b*bandLog n p))
  · exact (by ring : _ = bandRemainder n p * (p * OrdinaryWildThreeHalves.scalarTailPrice M (n-1) u)).le.trans q
  unfold bandRemainder
  exact le_of_eq (by ring)

theorem scale_upper [NeZero n][NeZero p] (dim:enough n p (ell p)):
    error n p≤2*cubic n p:=by
  have p1:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ep:0≤ell p:=add_nonneg zero_le_one (log_nonneg p1)
  have le:ell p≤bandLog n p:=by
    unfold ell bandLog
    rw [log_mul (by positivity) (by positivity)]
    linarith [log_nonneg n1]
  have h:noise p≤cubic n p:=by
    apply (noise_bound n p ep dim).trans
    rw [←pow_succ]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ep le 3) (Nat.cast_nonneg _)
  rw [error,two_mul]
  exact add_le_add ((lower_band n p).2.trans (cube_cost n p).2.1) h

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 21. Reference estimates for random scales -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

variable [NeZero n] [NeZero p]

def Compare (P:RowLaw p) (n:ℕ) (ν:ProbabilityMeasure ℝ) (t d:ℝ):Prop:=
  |(sample P n).real {x|maximum .absolute x≤t}-referenceCDF p t|≤d ∧
  (sample P n).real (devRef ν t d)≤d

omit [NeZero n] in
theorem compare_mono {d e:ℝ} (h:Compare P n ν t d) (le:d≤e): Compare P n ν t e:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  exact ⟨h.1.trans le,(measureReal_mono (μ:=sample P n)
    (show devRef ν t e⊆devRef ν t d from fun _ v=>le.trans v)).trans (h.2.trans le)⟩

theorem benchmark_window (wt:matching ν B) (kp:1≤U) (ep:0<η) (eu:η≤1)
    (fam:Family R U) (np:n≤p) (pp:4≤(p:ℝ)) (lp:1≤log p)
    (w:Leverage.Window n p B U η t) (tiny:coeff B U η*error n p≤1):
    Compare R n ν t (coeff B U η*error n p):=by
  let e:=factor η*error n p
  have nn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:0<sharpScale n p:=div_pos (sq_pos_of_pos (zero_lt_one.trans_le lp)) (zero_lt_one.trans_le nn)
  have hp:=error_dom n p
  have pe:sharpScale n p≤e:=hp.trans (le_mul_of_one_le_left (sp.trans_le hp).le (factor_one η))
  have pe':=sp.trans_le pe
  have cp:=budget_pos B kp ep eu
  have dp:ScaleMix.budget B U η*sharpScale n p+e≤coeff B U η*error n p:=by
    rw [coeff,add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hp cp.le) le_rfl
  have ed:e≤coeff B U η*error n p:=le_trans (le_add_of_nonneg_left (mul_nonneg cp.le sp.le)) dp
  have tp:0<t:=by nlinarith [w.safe.nn,w.safe.xp]
  have pp':0<(p:ℝ):=by linarith
  have minor:=negligible n p nn (Nat.cast_le.mpr np) pp lp w.lo
  have cut:=div_le_div_of_nonneg_right pe (by norm_num:0≤(2:ℝ))
  constructor
  · refine law_close fam _ (measurableSet_le TwoRunLaws.absolute_max_measurable measurable_const) ?_
      (fun s hs=>(Leverage.both_means s hs w.safe kp wt ep eu).1.trans
        ((le_add_of_nonneg_right pe'.le).trans dp))
    intro d hd;ext x;simp only [mem_preimage,mem_setOf_eq,(keep d hd x ν t).1]
  apply law_bound fam _ (ref_dev_m ..)
  · intro d hd;ext x;simp only [mem_preimage,devRef,mem_setOf_eq,(keep d hd x ν t).2]
  intro s hs
  have tail:=(Leverage.deviation kp hs tp w.safe.xp wt w.big w.lg (zero_lt_one.trans_le lp) pe'
      (ed.trans tiny) (small_charge n p tp lp pp' w.hi w.safe.den)
      (minor.1.trans cut) (minor.2.trans cut) : (profile s).real (dev s ν t e)≤e)
  apply le_trans _ (tail.trans ed)
  apply measureReal_mono _ (measure_ne_top _ _)
  intro x hx
  simp only [mem_setOf_eq,devRef,dev] at hx ⊢
  linarith only [hx,dp,(Leverage.both_means s hs w.safe kp wt ep eu).2,
    abs_sub_le (wildCDF ν t x) (centerCDF s ν t) (referenceCDF p t)]

omit [NeZero n] [NeZero p] in
theorem benchmark (wt:matching ν B) (kp:1≤U) (ep:0<η) (eu:η≤1):
    ∃(N:ℕ)(d T:ℝ),0<d ∧ 0<T ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (R:RowLaw p),
    N≤n→n≤p→enough n p (ell p)→cubic n p≤d→Family R U→
    ∀t,referenceCDF p t∈Icc η (1-η)→Compare R n ν t (T*cubic n p):=by
  obtain ⟨k,large⟩:=ScaleMix.uniform_safe B kp ep
  obtain ⟨m,mid⟩:=Leverage.uniform_window (k+1) B kp ep
  let T:=2*coeff B U η
  have cp:=budget_pos B kp ep eu
  have ca:ScaleMix.budget B U η+1≤T:=by unfold T coeff;linarith [factor_one η]
  have tp:0<T:=by linarith
  refine ⟨max m (k+4),min (1/((k:ℝ)+1)) (1/T),T,by positivity,tp,?_⟩
  intro n p hn hpp R N np dim sm fam t ct
  have kn:k+4≤n:=(le_max_right ..).trans N
  have pp:4≤(p:ℝ):=by exact_mod_cast (show 4≤p by omega)
  have lp:1≤log p:=(le_log_iff_exp_le (by linarith:0<(p:ℝ))).mpr
    (by have l:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (x:=1) (by norm_num));linarith)
  have nn:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:0<sharpScale n p:=div_pos (sq_pos_of_pos (zero_lt_one.trans_le lp)) (zero_lt_one.trans_le nn)
  have le:sharpScale n p≤cubic n p:=(lower_band n p).2.trans (cube_cost n p).2.1
  by_cases big:n^(k+1)≤p
  · have w:=large n p (by omega) big (le.trans (sm.trans (min_le_left ..))) t ct
    have h:=ScaleMix.reference_bounds fam wt kp ep eu w sp
    have q:Compare R n ν t ((ScaleMix.budget B U η+1)*sharpScale n p):=
      ⟨h.1.trans (by nlinarith),h.2.trans (by nlinarith)⟩
    exact compare_mono q (mul_le_mul ca le sp.le tp.le)
  have v:coeff B U η*error n p≤T*cubic n p:=by
    apply (mul_le_mul_of_nonneg_left (scale_upper dim) (by unfold T at tp;linarith:0≤coeff B U η)).trans_eq
    unfold T;ring
  have z:=sm.trans (min_le_right ..)
  rw [le_div_iff₀ tp,mul_comm] at z
  exact compare_mono (benchmark_window wt kp ep eu fam np pp lp
    (mid n p ((le_max_left ..).trans N) np (le_of_not_ge big) t ct) (v.trans z)) v

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 22. Transferring the two endpoint estimates -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

variable [NeZero n] [NeZero p]

omit [NeZero n] [NeZero p] in
theorem critical_floor (n p:ℕ) [NeZero p] (ep:0<η)
    (large:centralDimension 1 (η/2)≤p) (cent:referenceCDF p t∈Icc η (1-η)):
    √((lowerEnvelope p (centralOffset 1 (η/2)))^2+2)≤t:=by
  obtain ⟨d,f⟩:=normal_inputs n p 1
  rw [←identity_curve] at cent
  exact central_above_envelope _ _ (design d) f zero_lt_one (half_pos ep)
    (central_abs _ ep cent).1 large

theorem transfer_sparse {A T:ℝ} (ap:0<A) (cp:0<C) (_tp:0<T)
    (mn:0≤M) (bn:0≤b) (pair:sparse n P R) (data:dataClass P M κ K) (ref:dataClass R M κ K)
    (big:4≤n) (tiny:cubic n p≤1) (tv:√((lowerEnvelope p b)^2+2)≤t)
    (aeP:(sample P n).real {x|¬adaptive ν (lowerEnvelope p b) A (cubic n p) x}≤C*cubic n p)
    (aeR:(sample R n).real {x|¬adaptive ν (lowerEnvelope p b) A (cubic n p) x}≤C*cubic n p)
    (bench:Compare R n ν t (T*cubic n p)):
    Compare P n ν t ((T+2*A+2*C+envelopeTailConstant M b)*cubic n p):=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have pos:0≤envelopeTailConstant M b:=by unfold envelopeTailConstant;positivity
  have e:0<cubic n p:=(cube_cost n p).2.2
  constructor
  · have w:=sparse_raw pair data ref mn bn big tiny tv
    apply (abs_sub_le _ ((sample R n).real {x|maximum .absolute x≤t}) _).trans
    apply (add_le_add w bench.1).trans
    linarith only [mul_pos ap e,mul_pos cp e]
  have ht:lowerEnvelope p b≤t:=(le_sqrt_of_sq_le (show (lowerEnvelope p b)^2≤
    (lowerEnvelope p b)^2+2 by linarith)).trans tv
  have w:=sparse_shift (e:=T*cubic n p) ap ht pair aeP aeR
  apply le_trans _ (le_trans w _)
  · apply measureReal_mono _ (measure_ne_top _ _)
    intro x hx
    apply le_trans _ (show _≤|wildCDF ν t x-referenceCDF p t| from hx)
    linarith only [mul_nonneg pos e.le,mul_pos cp e]
  linarith only [bench.2,mul_pos ap e,mul_nonneg pos e.le]

omit [NeZero n] in
theorem coverage_compare {d:ℝ} (ep:0<η) (ha:a∈Icc η (1-η)) (dp:0<d) (du:d≤η/2)
    (check:∀t,referenceCDF p t∈Icc (η/2) (1-η/2)→Compare P n ν t d):
    |signedError ν n P a|≤4*d:=by
  have left:a-d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  have right:a+d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨l,L⟩:=(central_reference (p:=p) ep).hits _ left
  obtain ⟨r,R⟩:=(central_reference (p:=p) ep).hits _ right
  obtain ⟨u,v⟩:=check l (L.symm ▸ left)
  obtain ⟨y,z⟩:=check r (R.symm ▸ right)
  rw [L] at u
  rw [R] at y
  rw [show 4*d=2*d+2*d by ring]
  apply fixed_bracket P L.le R.ge _ _ v z
  · linarith only [(abs_le.mp u).1]
  · linarith only [(abs_le.mp y).2]

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 23. Coverage with sparse changes to dependent rows -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

/-- Coupled rows may differ on a set that depends on the entire pair.
No independence between coordinates in that set is needed. -/
theorem sparse_coverage (wt:matching ν B) (up:1≤U) (mn:0≤M) (ep:0<η) (eu:η<1/2):
    ∃J:ℝ,0<J ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P R:RowLaw p) (κ K:ℝ),
    n≤p→enough n p (ell p)→dataClass P M κ K→dataClass R M κ K→
    Family R U→sparse n P R→
    uniformError P (wildSingle (n:=n) ν .absolute) η≤J*cubic n p:=by
  let b:=centralOffset 1 (η/2/2)
  let c:=centralDimension 1 (η/2/2)
  have bn:0≤b:=centralOffset_nonneg ..
  have cz:0<c:=zero_lt_one.trans_le (OrdinaryWildThreeHalves.centralDimension_one ..)
  obtain ⟨N,d,T,dp,tp,base⟩:=benchmark wt up (half_pos ep) (by linarith)
  obtain ⟨A,C,ap,cp,est⟩:=Leverage.envelope wt mn bn
  let F:=T+2*A+2*C+envelopeTailConstant M b
  have fee:0≤envelopeTailConstant M b:=by unfold envelopeTailConstant;positivity
  have fp:0<F:=by unfold F;positivity
  let J:=(N:ℝ)+4+c+1/d+1+4*F+F/(η/2)
  have jp:0<J:=by unfold J;positivity
  have jn:(N:ℝ)+4+c≤J:=by
    unfold J;linarith [one_div_pos.mpr dp,show 0<F/(η/2) by positivity]
  have jd:1/d≤J:=by unfold J;linarith [Nat.cast_nonneg (α:=ℝ) N,show 0<F/(η/2) by positivity]
  have j1:1≤J:=by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have jf:4*F≤J:=by
    unfold J;linarith [Nat.cast_nonneg (α:=ℝ) N,one_div_pos.mpr dp,show 0<F/(η/2) by positivity]
  have jh:F/(η/2)≤J:=le_add_of_nonneg_left (by positivity)
  refine ⟨J,jp,?_⟩
  intro n p hn hp P R κ K np dim data ref fam pair
  apply (uniform_iff ep eu P).mpr
  intro a ha
  have nz:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have cost:=cube_cost n p
  by_cases low:1≤J*cubic n p
  · letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
    exact (unit_dist (show coverage P (wildSingle (n:=n) ν .absolute) a∈Icc (0:ℝ) 1
        from ⟨measureReal_nonneg,measureReal_le_one⟩)
      ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩).trans low
  have sm:=not_le.mp low
  have jn':J<n:=by
    have r: J*(1/(n:ℝ))<1:=(mul_le_mul_of_nonneg_left cost.1 jp.le).trans_lt sm
    rw [←mul_div_assoc,div_lt_one nz] at r;linarith
  have big:4≤n:=by exact_mod_cast (show (4:ℝ)≤n by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have nn:N≤n:=by exact_mod_cast (show (N:ℝ)≤n by linarith)
  have large:c≤p:=by linarith [Nat.cast_nonneg (α:=ℝ) N,show (n:ℝ)≤p from Nat.cast_le.mpr np]
  have tiny:cubic n p≤1:=(le_mul_of_one_le_left cost.2.2.le j1).trans sm.le
  have tiny':cubic n p≤d:=by
    have v:=(mul_le_mul_of_nonneg_right jd cost.2.2.le).trans sm.le
    rw [div_mul_eq_mul_div,div_le_iff₀ dp] at v;linarith
  have cent:F*cubic n p≤η/2:=by
    have v:=(mul_le_mul_of_nonneg_right jh cost.2.2.le).trans sm.le
    rw [div_mul_eq_mul_div,div_le_iff₀ (half_pos ep)] at v;linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right jf cost.2.2.le)
  rw [mul_assoc]
  apply coverage_compare ep ha (mul_pos fp cost.2.2) cent
  intro t ct
  exact transfer_sparse ap cp tp mn bn pair data ref big tiny
    (critical_floor n p (half_pos ep) large ct)
    (est n p P κ K data) (est n p R κ K ref)
    (base n p R nn np dim tiny' fam t ct)

theorem from_data (wt:matching ν B) (up:1≤U) (mn:0≤M) (ep:0<η) (eu:η<1/2):
    ∃J:ℝ,0<J ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P R:RowLaw p) (κ K S b ρ:ℝ),
    n≤p→enough n p (ell p)→Data S M κ K b ρ n P→Data S M κ K b ρ n R→
    Family R U→sparse n P R→
    uniformError P (wildSingle (n:=n) ν .absolute) η≤J*cubic n p:=by
  obtain ⟨J,jp,q⟩:=sparse_coverage wt up mn ep eu
  exact ⟨J,jp,fun n p _ _ P R κ K _ _ _ np dim a b=>q n p P R κ K np dim (design a) (design b)⟩

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 24. A single good event for the actual cutoffs at all central levels -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

variable [NeZero p] {β:ℝ}

theorem risk {z d:ℝ} (P:RowLaw p) (dp:0<d)
    (m:(∫x,errSq ν t z x ∂sample P n)≤C*relaxed n p):
    (sample P n).real {x|d≤|wildCDF ν t x-z|}≤(C/d^2)*relaxed n p:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let E:={x:Rows n p|d≤|wildCDF ν t x-z|}
  have me:MeasurableSet E:=measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const _).abs
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos dp)]
  apply le_trans _ m
  change μ.real E*d^2≤∫x,errSq ν t z x ∂μ
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator me]
  apply integral_mono ((integrable_const _).indicator me) (errSq_integrable μ ν t z)
  intro x
  by_cases hx:x∈E
  · rw [indicator_of_mem hx,errSq,←sq_abs (wildCDF ν t x-z)]
    exact pow_le_pow_left₀ dp.le hx _
  rw [indicator_of_not_mem hx]
  exact sq_nonneg _

def control (ν:ProbabilityMeasure ℝ) (η A:ℝ) (x:Rows n p):Prop:=
  ∃l r:ℝ, wildCDF ν l x<η/2 ∧ 1-η/2<wildCDF ν r x ∧ adaptive ν l A (cubic n p) x

omit [NeZero p] in
theorem full_control (h:Parameters ν B η β M κ K b ρ):
    ∃A C S:ℝ,0<A ∧ 0<C ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p),
      Data S M κ K b ρ n P→∃E:Set (Rows n p),MeasurableSet E ∧
      (sample P n).real E≤C*relaxed n p ∧ ∀x,x∉E→control ν η A x:=by
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  have sub:Parameters ν B (η/2) β M κ K b ρ:={h with eta_pos:=half_pos ep,eta_lt:=by linarith}
  obtain ⟨C,S,cp,sp,mse⟩:=actual_mse sub
  let e:=η/2/2
  have ez:0<e:=half_pos (half_pos ep)
  obtain ⟨A,J,ap,jp,bnd⟩:=uniform_adaptive h.weights h.moment (h.lower.trans_le h.ordered) ez
  refine ⟨A,4*J+C/e^2+C/e^2,S,ap,by positivity,sp,?_⟩
  intro n p hn hp P data
  obtain ⟨F,fac⟩:=Manuscript.exists_gaussian_factor P h.lower.le data.spectrum
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨E,me,pe,ok⟩:=bnd n p P F (design data) fac
  have ref:Reference (curve F) (η/2):=
    ⟨curve_mono F,curve_range F,fun z hz=>
      ⟨factorRadius F z,reference_level P F data.std fac ez hz⟩⟩
  have ee:e≤1-e:=by unfold e;linarith
  obtain ⟨l,hl⟩:=ref.hits e ⟨le_rfl,ee⟩
  obtain ⟨r,hr⟩:=ref.hits (1-e) ⟨ee,le_rfl⟩
  have lc:curve F l∈Icc e (1-e):=by rw [hl];exact ⟨le_rfl,ee⟩
  have rc:curve F r∈Icc e (1-e):=by rw [hr];exact ⟨ee,le_rfl⟩
  let Z:=fun t:ℝ=>{x:Rows n p | e≤|wildCDF ν t x-curve F t|}
  have mz(t):MeasurableSet (Z t):=measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const _).abs
  have prob(t)(ct:curve F t∈Icc e (1-e)): μ.real (Z t)≤C/e^2*relaxed n p:=
    risk P ez (mse n p P F data fac t ct)
  refine ⟨E∪Z l∪Z r,(me.union (mz l)).union (mz r),?_,?_⟩
  · have d:cubic n p≤4*relaxed n p:=by rw [cubic_eq];exact Replica.budget n p
    have pe':μ.real E≤4*J*relaxed n p:=by
      exact (pe.trans (mul_le_mul_of_nonneg_left d jp.le)).trans_eq (by ring)
    rw [add_mul,add_mul]
    exact (measureReal_union_le ..).trans (add_le_add
      ((measureReal_union_le ..).trans (add_le_add pe' (prob l lc))) (prob r rc))
  intro x hx
  have vl:|wildCDF ν l x-curve F l|<e:=lt_of_not_ge fun z=>hx (Or.inl (Or.inr z))
  have vr:|wildCDF ν r x-curve F r|<e:=lt_of_not_ge fun z=>hx (Or.inr z)
  refine ⟨l,r,?_,?_,ok x (fun g=>hx (Or.inl (Or.inl g))) l lc⟩
  · unfold e at *;linarith only [hl,(abs_lt.mp vl).2]
  · unfold e at *;linarith only [hr,(abs_lt.mp vr).1]

theorem cutoff_adaptive {x:Rows n p} {A:ℝ} (c:control ν η A x) (ha:a∈Icc (η/2) (1-η/2)):
    adaptive ν (fitted ν a x) A (cubic n p) x:=by
  obtain ⟨l,r,left,right,ok⟩:=c
  have le:=(cutoff_bracket ν x (left.trans_le ha.1) (ha.2.trans right.le)).1
  intro J
  apply le_trans _ (ok J)
  exact Finset.sum_le_sum fun j _=>measureReal_mono (fun w hw=>le.trans hw)

theorem deletion_difference {x y:Rows n p} {A:ℝ} (c:control ν η A x)
    (ha:a∈Icc (η/2) (1-η/2)) (J:Finset (Fin p)) (same:∀j,j∉J→∀i,x i j=y i j):
    wildCDF ν (fitted ν a x) y-wildCDF ν (fitted ν a x) x≤
      A*((J.card:ℝ)/p+cubic n p):=adaptive_price (cutoff_adaptive c ha) le_rfl J same

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 25. Exact ordering of left quantiles and the resulting test events -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

def deletion (x y:Rows n p) (J:Finset (Fin p)):Prop:=
  (∀j,j∉J→∀i,x i j=y i j) ∧ ∀j,j∈J→∀i,y i j=0

variable [NeZero p] {x y:Rows n p} {J:Finset (Fin p)} {A e:ℝ}

theorem dominates (del:deletion x y J) (ν:ProbabilityMeasure ℝ) (v:ℝ):
    wildCDF ν v x≤wildCDF ν v y:=by
  rw [accepted_prob,accepted_prob]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro w hw
  have b:=(passes_iff v x w).mp hw
  apply (passes_iff v y w).mpr
  intro j
  by_cases m:j∈J
  · have l:0≤v:=le_trans (abs_nonneg _) (b j)
    simpa [score,del.2 j m] using l
  rw [show (fun i=>y i j)=(fun i=>x i j) from (funext (del.1 j m)).symm]
  exact b j

theorem order_inf {α γ l r:ℝ} (low:wildCDF ν l x<α) (high:γ≤wildCDF ν r y)
    (incl:∀t,γ≤wildCDF ν t y→α≤wildCDF ν t x):
    fitted ν α x≤fitted ν γ y:=by
  let U:={t:ℝ | α≤wildCDF ν t x}
  let V:={t:ℝ | γ≤wildCDF ν t y}
  have bd:BddBelow U:=⟨l,fun v hv=>le_of_not_gt fun b=>not_le.mpr low
    (le_trans hv (wildCDF_mono ν x b.le))⟩
  change sInf U≤sInf V
  exact le_csInf (show V.Nonempty from ⟨r,high⟩) fun t ht=>csInf_le bd (incl t ht)

theorem sandwich (c:control ν η A x) (ha:a∈Icc η (1-η)) (del:deletion x y J)
    (price:A*((J.card:ℝ)/p+cubic n p)≤e) (ep:0≤e) (eu:e≤η/2):
    fitted ν (a-e) x≤fitted ν a y ∧ fitted ν a y≤fitted ν a x ∧
    fitted ν a x≤fitted ν (a+e) y:=by
  obtain ⟨l,r,lo,hi,reg⟩:=c
  have more:=dominates del ν
  have closer(v)(lv:l≤v):wildCDF ν v y-wildCDF ν v x≤e:=
    (adaptive_price reg lv J del.1).trans price
  have yl:wildCDF ν l y<a:=by linarith [ha.1,closer l le_rfl]
  have yr:a+e≤wildCDF ν r y:=by linarith [ha.2,more r]
  refine ⟨order_inf (show wildCDF ν l x<a-e by linarith [ha.1])
    (show a≤wildCDF ν r y by linarith) ?_,order_inf yl (show a≤wildCDF ν r x by linarith [ha.2])
    (fun t h=>h.trans (more t)),order_inf (show wildCDF ν l x<a by linarith [ha.1]) yr ?_⟩
  · intro v hv
    have lv:l≤v:=le_of_not_gt fun u=>not_le.mpr yl (hv.trans (wildCDF_mono ν y u.le))
    linarith only [hv,closer v lv]
  · intro v hv
    have lv:l≤v:=le_of_not_gt fun u=>not_le.mpr yl
      ((show a≤a+e by linarith).trans (hv.trans (wildCDF_mono ν y u.le)))
    linarith only [hv,closer v lv]

/-- This quantity always keeps the original observed statistic. Only the
array used in fitting the conditional critical value is transformed. -/
def testError (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (Y:Rows n p→Rows n p) (a:ℝ):=
  (sample P n).real {x | maximum .absolute x≤fitted ν a (Y x)}-a

theorem transfer_levels (P:RowLaw p) (ν:ProbabilityMeasure ℝ) (Y:Rows n p→Rows n p)
    (ha:a∈Icc η (1-η)) (ep:0≤e) (eu:e≤η/2) (E:Set (Rows n p)) (prob:(sample P n).real E≤C)
    (ok:∀x,x∉E→control ν η A x)
    (del:∀x,x∉E→∃J,deletion x (Y x) J ∧ A*((J.card:ℝ)/p+cubic n p)≤e):
    signedError ν n P (a-e)-e-C≤testError P ν Y a ∧
    testError P ν Y a≤signedError ν n P a+C ∧
    signedError ν n P a≤testError P ν Y (a+e)+e+C:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let F:=fun a=>{x:Rows n p|maximum .absolute x≤fitted ν a x}
  let G:=fun a=>{x:Rows n p|maximum .absolute x≤fitted ν a (Y x)}
  have m(x)(hx:x∉E):fitted ν (a-e) x≤fitted ν a (Y x) ∧ fitted ν a (Y x)≤fitted ν a x ∧
      fitted ν a x≤fitted ν (a+e) (Y x):=by
    obtain ⟨J,j,p⟩:=del x hx
    exact sandwich (ok x hx) ha j p ep eu
  have rule (U V:Set (Rows n p)) (d:∀x,x∉E→x∈U→x∈V):μ.real U≤μ.real V+C:=by
    have sub:U⊆V∪E:=by
      intro x h;by_cases ex:x∈E
      · exact Or.inr ex
      exact Or.inl (d x ex h)
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl prob))
  have l:=rule (F (a-e)) (G a) (fun x hx h=>le_trans h (m x hx).1)
  have u:=rule (G a) (F a) (fun x hx h=>le_trans h (m x hx).2.1)
  have r:=rule (F a) (G (a+e)) (fun x hx h=>le_trans h (m x hx).2.2)
  change μ.real (F (a-e))-(a-e)-e-C≤μ.real (G a)-a ∧
    μ.real (G a)-a≤μ.real (F a)-a+C ∧ μ.real (F a)-a≤μ.real (G (a+e))-(a+e)+e+C
  exact ⟨by linarith only [l],by linarith only [u],by linarith only [r]⟩

end SelfNormalized.WildCube.Leverage
end
end

/-! ## 26. Coverage transfer for data-dependent deletions in the bootstrap sample -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.Leverage
open Experiments Specification PositiveScalar Gaussian Concentration Cone ScaleMix
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η K a u : ℝ}
set_option maxHeartbeats 1200000

open OrdinaryWildThreeHalves (boundedRows centerGramBad centerGramBad_prob centerGramBad_measurable
  centerGram_good millsRow millsRow_measurable millsRow_bounded millsRow_mean partialSN
  BoundedDesignMills ordinary_fitted_mills_from_design lowerEnvelope envelope_mills_budget
  dataClass logSize logSize_ge_one rate_squared lowerEnvelope_cube_budget exp_gram_union_budget
  bounded_design_mills_ordinary fitted_mills_parameter_budget centralOffset centralOffset_nonneg
  centralDimension central_above_envelope)
variable {M L H H₀ b r κ S ρ C α δ:ℝ} {P:RowLaw p}
open EmpiricalCube Replica
open Information (changes changes_m Coupled)
open OrdinaryWildThreeHalves.Move (transfer_weight design central_abs)
variable {R:RowLaw p}
open OrdinaryWildThreeHalves (envelopeTailConstant scalar_envelope_sum)
variable {U:ℝ}

variable {β:ℝ}

theorem adaptive_deletion (h:Parameters ν B η β M κ K b ρ) {L:ℝ} (lp:0≤L):
    ∃J S:ℝ,0<J ∧ 0<S ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p),Data S M κ K b ρ n P→
      ∀Y:Rows n p→Rows n p, (∀x,∃I,deletion x (Y x) I ∧ (I.card:ℝ)/p≤L*relaxed n p)→
      ∀d:ℝ,0≤d→
      ((∀a∈Icc (η/2) (1-η/2),|testError P ν Y a|≤d) →
        uniformError P (wildSingle (n:=n) ν .absolute) η≤d+J*relaxed n p) ∧
      (uniformError P (wildSingle (n:=n) ν .absolute) (η/2)≤d →
        ∀a∈Icc η (1-η),|testError P ν Y a|≤d+J*relaxed n p):=by
  obtain ⟨A,C,S,ap,cp,sp,g⟩:=full_control h
  have ep:=h.eta_pos
  have eu:=h.eta_lt
  let V:=A*(L+4)
  have vp:0<V:=by unfold V;positivity
  let J:=V+C+V/(η/2)
  have jp:0<J:=by unfold J;positivity
  refine ⟨J,S,jp,sp,?_⟩
  intro n p hn hp P data Y del d dn
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  obtain ⟨E,_,bnd,ok⟩:=g n p P data
  have rp:=Replica.relaxed_pos n p
  let e:=V*relaxed n p
  have en:0≤e:=mul_nonneg vp.le rp.le
  have fee:e+C*relaxed n p≤J*relaxed n p:=by
    rw [show e+C*relaxed n p=(V+C)*relaxed n p by unfold e;ring]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) rp.le
  have dp(x)(_:x∉E):∃I,deletion x (Y x) I ∧ A*((I.card:ℝ)/p+cubic n p)≤e:=by
    obtain ⟨I,hi,m⟩:=del x
    have u:cubic n p≤4*relaxed n p:=by rw [cubic_eq];exact Replica.budget n p
    refine ⟨I,hi,?_⟩
    unfold e V;rw [mul_assoc,add_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add m u) ap.le
  have mid{a:ℝ} (ha:a∈Icc η (1-η)):a∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  by_cases small:e≤η/2
  · constructor
    · intro bound
      apply (uniform_iff ep eu P).mpr
      intro a ha
      obtain ⟨_,lo,hi⟩:=transfer_levels P ν Y ha en small E bnd ok dp
      have ba:=(abs_le.mp (bound a (mid ha))).1
      have bb:=(abs_le.mp (bound (a+e) ⟨by linarith [ha.1],by linarith [ha.2]⟩)).2
      exact abs_le.mpr ⟨by linarith only [ba,lo,fee,en],by linarith only [hi,bb,fee]⟩
    intro raw a ha
    have bound:=(uniform_iff (half_pos ep) (by linarith) P).mp raw
    obtain ⟨lo,hi,_⟩:=transfer_levels P ν Y ha en small E bnd ok dp
    have ba:=(abs_le.mp (bound (a-e) ⟨by linarith [ha.1],by linarith [ha.2]⟩)).1
    have bb:=(abs_le.mp (bound a (mid ha))).2
    exact abs_le.mpr ⟨by linarith only [lo,ba,fee],by linarith only [hi,bb,fee,en]⟩
  have one:1≤d+J*relaxed n p:=by
    apply le_add_of_nonneg_of_le dn
    apply le_trans _ (mul_le_mul_of_nonneg_right (show V/(η/2)≤J from
      le_add_of_nonneg_left (by positivity)) rp.le)
    rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ep),one_mul];exact (not_le.mp small).le
  have unit(a)(ha:a∈Icc η (1-η)) (U:Set (Rows n p)):|μ.real U-a|≤d+J*relaxed n p:=
    (unit_dist ⟨measureReal_nonneg,measureReal_le_one⟩
      ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩).trans one
  constructor
  · intro _
    apply (uniform_iff ep eu P).mpr
    exact fun a ha=>unit a ha {x|wildSingle ν .absolute x a}
  exact fun _ a ha=>unit a ha {x|maximum .absolute x≤fitted ν a (Y x)}

end SelfNormalized.WildCube.Leverage
end
end
