import Theorem43SingleLinear

/-!
# Single wild bootstrap for maxima of absolute self-normalized sums

The statistic, conditional left quantile and acceptance event are the ones in
Theorem43SingleProgress. No independent calibration fold is used.

The main declarations in SelfNormalized.WildCube.ScaleMix are
* single_units and single_neighbor, the two uniform large-dimension results
* combined, which also includes the unrestricted slowly growing range
* signed_crossing and balance_proved, bounds on the actual signed differences
* remaining_iff, a reduction for each of the two proposed rates

The extra conditions on the large-dimension law are part of the statements.
The file does not prove Theorem43Single for all row laws.
-/

/-! ## 1. Deviation of the eigenvalue and trace in a Gaussian quadratic cone -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}

set_option maxHeartbeats 1200000
def toll (n:ℕ) (x H:ℝ):=H*x^2/n

theorem moments {V D T U P l:ℝ} {a:Fin n→ℝ}
    (r:Reduction n x H V D T U P l a)
    (np:0<(n:ℝ))(hx:1≤x)(hH:1≤H)(sm:1000*toll n x H≤1)
    (big:(n:ℝ)/2≤V)(gap:|T-V|≤H*x):
    |x-Cone.moment a 1|≤12*toll n x H ∧ Cone.moment a 2≤8*toll n x H ∧ x*H/l≤4*toll n x H:=by
  have hp:=zero_lt_one.trans_le hH
  have xp:=zero_lt_one.trans_le hx
  have ep:0<toll n x H:=by unfold toll;positivity
  have hh:H*x≤H*x^2:=mul_le_mul_of_nonneg_left (by nlinarith) hp.le
  have se:1000*(H*x^2)≤(n:ℝ):=by
    unfold toll at sm;rw [←mul_div_assoc,div_le_iff₀ np,one_mul] at sm;exact sm
  have l0:=r.pos
  have hl:(n:ℝ)/4≤l:=by linarith only [r.low,big,hh,se,np]
  have ab:|V-l|≤H*x:=abs_le.2 ⟨by linarith [r.high,mul_pos hp xp],by linarith [r.low]⟩
  have m:|x-Cone.moment a 1|≤12*toll n x H:=by
    apply le_of_mul_le_mul_right _ l0
    rw [←abs_of_pos l0,←abs_mul,abs_of_pos l0]
    have eq:(x-Cone.moment a 1)*l=(V-l)-x*(T-V)-x*(V-l):=by linarith only [r.first]
    rw [eq]
    have q:=mul_le_mul_of_nonneg_left hl (show 0≤12*toll n x H by positivity)
    rw [show 12*toll n x H*((n:ℝ)/4)=3*(H*x^2) by unfold toll;field_simp;ring] at q
    exact le_trans (abs_sub _ _) (by
      apply le_trans (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_mul,abs_mul,abs_of_pos xp]
      linarith only [ab,mul_le_mul_of_nonneg_left ab xp.le,mul_le_mul_of_nonneg_left gap xp.le,hh,q])
  have z:x*H/l*x≤4*toll n x H:=by
    rw [div_mul_eq_mul_div,div_le_iff₀ l0]
    have q:=mul_le_mul_of_nonneg_left hl (show 0≤4*toll n x H by positivity)
    rw [show 4*toll n x H*((n:ℝ)/4)=H*x^2 by unfold toll;field_simp] at q
    linarith
  have zn:0≤x*H/l:=by positivity
  have cap:Cone.moment a 1≤2*x:=by linarith [(abs_le.mp m).1]
  refine ⟨m,?_,(le_mul_of_one_le_right zn hx).trans z⟩
  have q:Cone.moment a 2≤x*H/l*Cone.moment a 1:=by
    unfold Cone.moment;rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _=>by rw [pow_one,sq];exact mul_le_mul_of_nonneg_right (r.bounded i).2 (r.bounded i).1
  exact q.trans (by linarith only [mul_le_mul_of_nonneg_left cap zn,z])

theorem lt_bound {V D T U P l:ℝ} {a:Fin n→ℝ}
    (r:Reduction n x H V D T U P l a)
    (np:0<(n:ℝ))(hx:1≤x)(hH:1≤H)(sm:1000*toll n x H≤1)
    (big:(n:ℝ)/2≤V)(gap:|T-V|≤H*x) {c:ℝ} (cp:0≤c)(cu:c≤6):
    |exp (logTilt x c a)-1|≤256*toll n x H:=by
  obtain ⟨m1,m2,m3⟩:=moments r np hx hH sm big gap
  have ep:0≤toll n x H:=by unfold toll;exact div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) np.le
  have xn:=zero_le_one.trans hx
  have hn:=zero_le_one.trans hH
  have ln:=r.pos
  have mn:0≤x*H/l:=by positivity
  have cn:=mul_le_mul cu m3 mn (by norm_num)
  have f:=tilt_price (x:=x) cp r.bounded (by linarith)
  have nn:0≤Cone.moment a 2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have b1:=mul_le_mul cu m1 (abs_nonneg _) (by norm_num)
  rw [←abs_of_nonneg cp,←abs_mul] at b1
  have b2:=mul_le_mul (pow_le_pow_left₀ cp cu 2) m2 nn (by norm_num)
  have b3:c^3*(x*H/l)≤1:=by
    have v:=mul_le_mul (pow_le_pow_left₀ cp cu 3) m3 mn (by norm_num)
    linarith
  have g:=f.trans ((mul_le_of_le_one_left nn b3).trans m2)
  have z:|logTilt x c a|≤128*toll n x H:=by
    have nn':0≤c^2*Cone.moment a 2:=by positivity
    exact abs_le.2 ⟨by linarith [(abs_le.mp b1).1,(abs_le.mp g).1],
      by linarith [(abs_le.mp b1).2,(abs_le.mp g).2]⟩
  exact (Real.abs_exp_sub_one_le (z.trans (by linarith))).trans (by linarith)

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 2. A relative tail bound at central levels -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}

set_option maxHeartbeats 1200000
def conemass (u:vectorN n) (v:Frame n) (x:ℝ):=
  (iidNormal n).real {z|0<form u v x (vec z)}

theorem reduce [NeZero n] {u:vectorN n} {v:Frame n} (bd:Cone.Bounded v H)
    (hp:0≤H) (xp:0≤x) (big:x*H<‖u‖^2):
    ∃l a, Reduction n x H (‖u‖^2) (energy v u) (Cone.trace v) (squareTrace v)
        (conemass u v x) l a:=by
  obtain ⟨b,d,h⟩:=diagonalize u v x
  obtain ⟨j,pos,low,high,q⟩:=h.root xp bd hp big
  refine ⟨d j,weightsOf d j,pos,low,high,q,h.coeff_range pos xp bd hp,
    h.coeff_sum pos,h.coeff_squares pos,?_⟩
  have eq:conemass u v x=(iidNormal n).real {z|quadratic (weightsOf d j) z<z j^2}:=by
    have f:=(rot_law b.repr.symm).measure_preimage (form_m u v x).nullMeasurableSet
    rw [conemass,Measure.real,←f]
    apply congrArg ENNReal.toReal
    apply congrArg (iidNormal n)
    ext z
    simp only [mem_preimage,mem_setOf_eq,h.rotate,diagonal_event pos]
  rw [eq]
  exact integrate_out _ j (by simp [weightsOf])

theorem uniform_tail [NeZero n] [NeZero p] {u:vectorN n} {v:Frame n}
    (bd:Cone.Bounded v H) (hx:1≤x) (hH:1≤H)(sm:1000*toll n x H≤1)
    (big:(n:ℝ)/2≤‖u‖^2)(gap:|Cone.trace v-‖u‖^2|≤H*x)
    (den:p*hazard x≤K) (rare:p*exp (-x)≤toll n x H):
    (p:ℝ)*|conemass u v x-tail x|≤20000*(K+1)*toll n x H:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pp:1≤(p:ℝ):=by exact_mod_cast NeZero.pos p
  have pn:=zero_le_one.trans pp
  have hp:=zero_lt_one.trans_le hH
  have xp:=zero_lt_one.trans_le hx
  let r:=toll n x H
  have rp:0<r:=by unfold r toll;positivity
  have tight:x*H<‖u‖^2:=by
    have d:H*x≤H*x^2:=mul_le_mul_of_nonneg_left (by nlinarith) hp.le
    unfold toll at sm;rw [←mul_div_assoc,div_le_iff₀ np,one_mul] at sm
    linarith
  obtain ⟨l,a,q⟩:=reduce bd hp.le xp.le tight
  have e(c:ℝ)(cp:0≤c)(cu:c≤6):|exp (logTilt x c a)-1|≤256*r:=
    lt_bound q np hx hH sm big gap cp cu
  have f(c:ℝ)(cp:0≤c)(cu:c≤1):difference x c a≤768*r:=by
    unfold difference
    linarith only [(abs_le.mp (e (2*c) (by positivity) (by linarith))).2,
      (abs_le.mp (e c cp (by linarith))).1]
  have u0:=hazard_pos xp
  have kh:hazard x≤K:=(le_mul_of_one_le_left u0.le pp).trans den
  have kn:=u0.trans_le kh
  have tiny:exp (logTilt x 6 a)≤2:=by
    have sh:1000*r≤1:=sm
    linarith only [sh,(abs_le.mp (e 6 (by norm_num) le_rfl)).2,rp]
  have base:=tail_bound (x:=x) (a:=a) (fun i=>(q.bounded i).1) xp
  rw [←q.exact_tail] at base
  have term:|2*hazard x*(exp (logTilt x 1 a)-1)|≤2*hazard x*(256*r):=by
    rw [abs_mul,abs_of_nonneg (by positivity:0≤2*hazard x)]
    exact mul_le_mul_of_nonneg_left (e 1 zero_le_one (by norm_num)) (by positivity)
  have ch:charge x a≤8*hazard x*(1536*r)+((1+4*hazard x)*exp (-x))*2:=by
    apply add_le_add _ (mul_le_mul_of_nonneg_left tiny (by positivity))
    exact (mul_le_mul_of_nonneg_left (show difference x 1 a+difference x (1/2) a≤1536*r by
      linarith only [f 1 zero_le_one le_rfl,f (1/2) (by norm_num) (by norm_num)])
      (by positivity:0≤8*hazard x/x)).trans
        (mul_le_mul_of_nonneg_right (div_le_self (by positivity) hx) (by positivity))
  apply (mul_le_mul_of_nonneg_left (ShortBand.triangle_bound (base.trans ch) term) pn).trans
  have t1:=mul_le_mul_of_nonneg_right den rp.le
  have t2:=mul_le_mul rare (show 1+4*hazard x≤1+4*K by linarith) (by positivity) rp.le
  change _≤20000*(K+1)*r
  change p*exp (-x)*(1+4*hazard x)≤r*(1+4*K) at t2
  linarith only [t1,t2,rp,mul_pos kn rp]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 3. Diagonal scales and centering as a change of quadratic form -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}

set_option maxHeartbeats 1200000

abbrev Line (n:ℕ):=Fin n→ℝ
def stretch (s:Line n) (z:vectorN n) := vec (fun i=>s i*z i)
def frame (s w:Line n) (h:ℝ) : Frame n := fun i=>stretch s (rows w h i)
def direction (s w:Line n) (h:ℝ) := stretch s (ray w h)
def times (s z:Line n):Line n:=fun i=>s i*z i
def run (s w:Line n) (h:ℝ) (z:Line n):ℝ :=
  ratio (fun i=>times s z i-h*∑j,times s z j) w
def doneProb (s w:Line n) (h t:ℝ) := (iidNormal n).real {z | run s w h z≤t}
def Range (s:Line n) (K:ℝ):Prop:=∀i,1≤(s i)^2 ∧ (s i)^2≤K

theorem run_meas (s w:Line n) (h t:ℝ):MeasurableSet {z|run s w h z≤t}:=by
  apply measurableSet_le _ measurable_const
  unfold run ratio times;fun_prop

theorem adj (s:Line n)(x y:vectorN n):⟪stretch s x,y⟫=⟪x,stretch s y⟫:=by
  rw [dot,dot];apply Finset.sum_congr rfl
  intro i _
  change s i*x i*y i=x i*(s i*y i)
  ring

theorem cone_eq (s w:Line n) (h:ℝ) (tp:0≤t):
    1-doneProb s w h t=conemass (direction s w h) (frame s w h) (t^2):=by
  have eq:{z|run s w h z≤t}ᶜ={z|0<form (direction s w h) (frame s w h) (t^2) (vec z)}:=by
    ext z
    have f:form (direction s w h) (frame s w h) (t^2) (vec z)=
        form (ray w h) (rows w h) (t^2) (vec (times s z)):=by
      simp only [form,direction,energy,frame,adj]
      rfl
    have e(i:Fin n):axisProj h (vec (times s z)) i=times s z i-h*∑j,times s z j:=by
      rw [axisProj,along_axis]
      change times s z i-h*Cone.moment (times s z) 1*1=_
      simp [Cone.moment]
    simp only [Set.mem_compl_iff,Set.mem_setOf_eq,not_le,f,form_event _ _ tp,e,run]
  rw [conemass,←eq,measureReal_compl (run_meas ..),measureReal_univ_eq_one];rfl

theorem scaled_bounds {s:Line n} (sc:Range s K) (x:vectorN n):
    ‖x‖^2≤‖stretch s x‖^2 ∧ ‖stretch s x‖^2≤K*‖x‖^2:=by
  rw [norm_sq,norm_sq,Finset.mul_sum]
  constructor <;> apply Finset.sum_le_sum <;>intro i _
  · change (x i)^2≤(s i*x i)^2
    rw [mul_pow];exact le_mul_of_one_le_left (sq_nonneg _) (sc i).1
  · change (s i*x i)^2≤K*(x i)^2
    rw [mul_pow];exact mul_le_mul_of_nonneg_right (sc i).2 (sq_nonneg _)

theorem scaled_frame {s w:Line n} (sc:Range s K) {h:ℝ} (sw:Switch n h)
    (wt:∀i,|w i|≤B)(en:B^2*K≤H):Cone.Bounded (frame s w h) H:=by
  intro z
  have f:energy (frame s w h) z=energy (rows w h) (stretch s z):=by
    simp only [energy,frame,adj]
  rw [f]
  apply (bounded_rows w wt sw _).trans
  apply (mul_le_mul_of_nonneg_left (scaled_bounds sc z).2 (sq_nonneg _)).trans
  rw [←mul_assoc];exact mul_le_mul_of_nonneg_right en (sq_nonneg _)

theorem trace_i (s w:Line n) (h:ℝ) (i:Fin n):
    ‖frame s w h i‖^2=(w i)^2*((s i)^2-2*h*(s i)^2+h^2*Cone.moment s 2):=by
  have g:frame s w h i=w i • (s i • basis i - h • vec s):=by
    ext j
    change s j*(rows w h i j)=w i*(s i*basis i j-h*s j)
    rw [rows,axisProj,basis_axis]
    change s j*(w i*(basis i j-h*1*1))=_
    by_cases q:j=i
    · subst j;ring
    · simp [basis,EuclideanSpace.single_apply,q,Ne.symm q];ring
  rw [g,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,norm_sub_sq_real,norm_smul,norm_smul,
    real_inner_smul_left,real_inner_smul_right,basis_get]
  have ue:‖basis i‖^2=1:=by simp [basis]
  have es:‖vec s‖^2=Cone.moment s 2:=by rw [norm_sq];rfl
  rw [mul_pow,mul_pow,ue,es,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  change _*((_*_)-2*(_*(h*s i))+_)=_
  ring

def cross (s w:Line n):=∑i,(s i)^2*w i
def total (s w:Line n):=∑i,(s i)^2*(w i)^2

theorem trace_id (s w:Line n)(h:ℝ):
    Cone.trace (frame s w h)=(1-2*h)*total s w+h^2*Cone.moment s 2*Cone.moment w 2:=by
  unfold Cone.trace total Cone.moment
  rw [Finset.mul_sum, Finset.mul_sum _ (fun i=>w i^2),←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _=>by rw [trace_i,Cone.moment];ring

theorem dir_id (s w:Line n)(h:ℝ):
    ‖direction s w h‖^2=total s w-2*offset w h*cross s w+(offset w h)^2*Cone.moment s 2:=by
  have y (i) : axisProj h (vec w) i = w i - offset w h := by
    rw [axisProj,along_axis]
    change w i - h*Cone.moment w 1 * 1 = _
    rw [mul_one,offset]
  rw [norm_sq,total,cross,Cone.moment,Finset.mul_sum,Finset.mul_sum,
      ←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl;intro i _
  change (s i*axisProj h (vec w) i)^2=_
  rw [y];ring

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 4. Control of the weighted trace and the numerator direction -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1500000
def cap (B:ℝ):=1+B^2
def widthC (B:ℝ):=16*(cap B)^2
def height (B K:ℝ):=1+4*K*cap B+4*K*widthC B
def radius (n:ℕ) (B x:ℝ):=√(widthC B*x*n)
theorem constants (B:ℝ) (kp:1≤K):
    1≤cap B ∧ 1≤widthC B ∧ 1≤height B K ∧ widthC B≤height B K ∧ B^2*K≤height B K:=by
  have d:1≤cap B:=by unfold cap; nlinarith
  have l:1≤widthC B:=by unfold widthC;nlinarith
  have q:=mul_le_mul_of_nonneg_right kp (by linarith : 0≤widthC B)
  have r:=mul_le_mul_of_nonneg_right kp (by linarith : 0≤cap B)
  unfold height; refine ⟨d,l,?_,?_,?_⟩
  · linarith
  · linarith
  · have a:B^2*K≤cap B*K:=by unfold cap;nlinarith
    linarith
theorem size [NeZero n] (kp:1≤K) (xp:1≤x) (sm:1000*toll n x (height B K)≤1) :
    0<radius n B x ∧ radius n B x≤(n:ℝ)/4 ∧ (radius n B x)^2=widthC B*x*n:=by
  obtain ⟨_,l,_,h,_⟩:=constants B kp
  have lp:0<widthC B:=by linarith
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have xp':0<x:=by linarith
  have y : widthC B*x≤(n:ℝ)/16:=by
    unfold toll at sm
    rw [←mul_div_assoc,div_le_iff₀ np] at sm
    have u:=mul_le_mul h (by nlinarith : x≤x^2) xp'.le (by linarith)
    nlinarith
  have e:(radius n B x)^2=widthC B*x*n:=Real.sq_sqrt (by positivity)
  exact ⟨by unfold radius;positivity,by nlinarith [mul_le_mul_of_nonneg_right y np.le],e⟩

def Good (s w:Line n) (B x:ℝ) (K:ℝ) :=
  (∀i,|w i|≤B) ∧ |Cone.moment w 1|≤radius n B x ∧
  |Cone.moment w 2-n|≤radius n B x ∧ |cross s w|≤K*radius n B x

theorem trace_close [NeZero n] {s w:Line n} (kp:1≤K) (sc:Range s K) (xp:1≤x)
    (sm:1000*toll n x (height B K)≤1) (gw:Good s w B x K):
    (n:ℝ)/2≤‖direction s w (1/n)‖^2 ∧
    |Cone.trace (frame s w (1/n))-‖direction s w (1/n)‖^2|≤height B K*x:=by
  obtain ⟨wt,m1,m2,cr⟩:=gw
  obtain ⟨rp,ru,re⟩:=size kp xp sm
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have kp':0<K:=by linarith
  have m:=sq_le_sq.mpr (m1.trans (le_abs_self _))
  constructor
  · apply le_trans _ (scaled_bounds sc (ray w (1/n))).1
    rw [numerator_sq w (center_switch n)]
    have small:1/(n:ℝ)*(Cone.moment w 1)^2≤n/16:=by
      rw [one_div,inv_mul_le_iff₀ np];nlinarith
    linarith [(abs_le.mp m2).1]
  have sp:0≤Cone.moment s 2:=by unfold Cone.moment; positivity
  have wp:0≤Cone.moment w 2:=by unfold Cone.moment; positivity
  have tp:0≤total s w:=by unfold total; positivity
  have sb:Cone.moment s 2≤(n:ℝ)*K:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>(sc i).2)
  have wb (i:Fin n):(w i)^2≤cap B:=by
    have m':=sq_le_sq.mpr ((wt i).trans (le_abs_self _))
    unfold cap;linarith
  have ws:Cone.moment w 2≤(n:ℝ)*cap B:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>wb i)
  have ts:total s w≤(n:ℝ)*(K*cap B):=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mul_le_mul (sc i).2 (wb i)
      (sq_nonneg _) kp'.le)
  have of1:|offset w (1/n)|≤1/(n:ℝ)*radius n B x:=by
    rw [offset,abs_mul,abs_of_pos (by positivity:0<1/(n:ℝ))]
    gcongr
  have of2:offset w (1/(n:ℝ))^2≤(1/(n:ℝ)*radius n B x)^2:=sq_le_sq.mpr (of1.trans (le_abs_self _))
  have cp:0≤cap B:=by unfold cap;positivity
  have e0:|-(2*(1/(n:ℝ))*total s w)|≤2*K*cap B:=by
    rw [abs_neg,abs_of_nonneg (by positivity : 0≤2*(1/(n:ℝ))*total s w)]
    apply (mul_le_mul_of_nonneg_left ts (by positivity:0≤2*(1/(n:ℝ)))).trans
    exact le_of_eq (by field_simp; ring)
  have e1:|(1/(n:ℝ))^2*Cone.moment s 2*Cone.moment w 2|≤K*cap B:=by
    rw [abs_of_nonneg (by positivity:0≤(1/(n:ℝ))^2*Cone.moment s 2*Cone.moment w 2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left sb (sq_nonneg ((1:ℝ)/n))) ws wp (by positivity)).trans
    exact le_of_eq (by field_simp; ring)
  have e2:|2*offset w (1/(n:ℝ))*cross s w|≤2*K*widthC B*x:=by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num: (0:ℝ)<2)]
    apply (mul_le_mul (mul_le_mul_of_nonneg_left of1 (by norm_num: (0:ℝ)≤2)) cr
      (abs_nonneg _) (by positivity)).trans
    exact le_of_eq (by field_simp;linear_combination 2*K*re)
  have e3:|-(offset w (1/(n:ℝ))^2*Cone.moment s 2)|≤K*widthC B*x:=by
    rw [abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) sp)]
    apply (mul_le_mul of2 sb sp (sq_nonneg _)).trans
    exact le_of_eq (by field_simp;linear_combination (n:ℝ)*K*re)
  rw [trace_id,dir_id]
  have u:=mul_le_mul_of_nonneg_left xp (mul_nonneg kp'.le cp)
  have v:0≤K*widthC B*x:=by
    unfold widthC; have :0<x:=by linarith
    positivity
  unfold height
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp e0).1,(abs_le.mp e0).2,(abs_le.mp e1).1,(abs_le.mp e1).2,
    (abs_le.mp e2).1,(abs_le.mp e2).2,(abs_le.mp e3).1,(abs_le.mp e3).2,u,v,xp,mul_nonneg kp'.le cp]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 5. Exceptional multipliers for a fixed scale column -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1200000
open OrdinaryWildThreeHalves.Move (support_null transfer_weight violation)
theorem deviation [NeZero n] {A:ℝ} (ap:0<A) (a:Line n) (au:∀i,|a i|≤A)
    (f:ℝ→ℝ) (mf:Measurable f) (zero:(∫u,f u ∂(ν:Measure ℝ))=0)
    (bound:∀ᵐu ∂(ν:Measure ℝ),|f u|≤cap B)
    (xp:1≤x) (ru:radius n B x≤(n:ℝ)/4) :
    (weights ν n).real {w|¬ |∑i,a i*f (w i)|≤A*radius n B x}≤2*exp (-x):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:1≤cap B:=by unfold cap; nlinarith
  have dx:0<cap B:=by linarith
  have xp':0<x:=by linarith
  have lp:0<widthC B:=by unfold widthC; positivity
  let T:=radius n B x
  have tp:0<T:=by unfold T radius; positivity
  have te:T^2=widthC B*x*n:=Real.sq_sqrt (by positivity)
  let c:Line n:=fun i=>T/n*(a i/A)
  have cu (i:Fin n):|c i|≤T/n:=by
    dsimp [c]
    rw [abs_mul,abs_of_pos (by positivity:0<T/n),abs_div,abs_of_pos ap]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one ap).mpr (au i))
  have ch (i:Fin n):|c i|≤1:=(cu i).trans ((div_le_one np).mpr (by unfold T;linarith))
  have su:∑i,(c i)^2≤widthC B*x:=by
    apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>sq_le_sq.mpr ((cu i).trans (le_abs_self _)))).trans
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    exact le_of_eq (by field_simp;linear_combination (n:ℝ)*te)
  have f1:=bounded_sum dp ν f mf zero bound c ch su
  have f2:=bounded_sum dp ν (fun u=> -f u) mf.neg (by rw [integral_neg,zero,neg_zero])
    (bound.mono fun _ h=>by rwa [abs_neg]) c ch su
  rw [show widthC B*x/(16*cap B^2)=x from by unfold widthC;field_simp] at f1 f2
  rw [two_mul]
  apply le_trans _ ((measureReal_union_le ..).trans (add_le_add f1 f2))
  refine measureReal_mono ?_
  intro w bad
  simp only [Set.mem_setOf_eq,not_le] at bad
  simp only [Set.mem_union,Set.mem_setOf_eq,mul_neg,Finset.sum_neg_distrib]
  have m:widthC B*x=T/n/A*(A*T):=by field_simp;linear_combination -A*te
  have b:∑i,c i*f (w i)=T/n/A*∑i,a i*f (w i):=by
    rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro i _
    unfold c; ring
  have g:=mul_lt_mul_of_pos_left bad (by positivity:0<T/(n:ℝ)/A)
  rw [←m] at g
  rw [b]
  rcases le_total 0 (∑i,a i*f (w i)) with h|h
  · rw [abs_of_nonneg h] at g;left;linarith [mul_pos lp xp']
  · rw [abs_of_nonpos h] at g;right;linarith [mul_pos lp xp']

theorem bad_size [NeZero n] {s:Line n} (h:matching ν B) (kp:1≤K) (sc:Range s K)
    (xp:1≤x) (sm:1000*toll n x (height B K)≤1) :
    (weights ν n).real {w|¬Good s w B x K}≤6*exp (-x):=by
  have ru:=(size kp xp sm).2.1
  have bt : ∀ᵐu ∂(ν:Measure ℝ),|u|≤cap B:=by
    filter_upwards [h.2.1] with u hu;unfold cap;nlinarith [sq_nonneg (B-1)]
  have b2 : ∀ᵐu ∂(ν:Measure ℝ),|u^2|≤cap B:=by
    filter_upwards [h.2.1] with u hu;unfold cap;rw [abs_of_nonneg (sq_nonneg _)]
    linarith [sq_le_sq.mpr (hu.trans (le_abs_self _))]
  have f2:Integrable (fun u:ℝ=>u^2) (ν:Measure ℝ):=(integrable_const (cap B)).mono' (by fun_prop) b2
  have z2:(∫u,u^2-1 ∂(ν:Measure ℝ))=0:=by
    rw [integral_sub f2 (integrable_const _),h.2.2.2.1,integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  have bc : ∀ᵐu ∂(ν:Measure ℝ),|u^2-1|≤cap B:=by
    filter_upwards [b2] with u hu
    exact abs_le.mpr ⟨by unfold cap;nlinarith,by linarith [le_abs_self (u^2)]⟩
  have a1:=deviation zero_lt_one (ones n) (by simp [ones]) (fun u=>u) measurable_id h.2.2.1 bt xp ru
  have a2:=deviation zero_lt_one (ones n) (by simp [ones]) (fun u=>u^2-1) (by fun_prop) z2 bc xp ru
  have a3:=deviation (by linarith:0<K) (fun i=>(s i)^2)
    (fun i=>by rw [abs_of_nonneg (sq_nonneg _)];exact (sc i).2)
    (fun u=>u) measurable_id h.2.2.1 bt xp ru
  have z : (weights ν n).real (violation n B) = 0 := support_null ν (transfer_weight h) n
  simp only [ones,one_mul,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one] at a1 a2
  apply le_trans _ (((measureReal_union_le ..).trans (add_le_add z.le
    ((measureReal_union_le ..).trans (add_le_add a1
    ((measureReal_union_le ..).trans (add_le_add a2 a3)))))) |>.trans (by linarith : (0:ℝ)+(2*exp (-x)+(2*exp (-x)+2*exp (-x)))≤6*exp (-x)))
  refine measureReal_mono ?_
  intro w
  simp only [mem_setOf_eq,mem_union,Good,Cone.moment,pow_one,cross,violation]
  tauto

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 6. A common threshold region and its dimension range -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1100000
open EmpiricalCube

def ceilingJ (η:ℝ) := 1+log (1/η)
structure Safe (n p:ℕ) (B K η t:ℝ) : Prop where
  nn: 0≤t
  xp: 1≤t^2
  sm: 1000*toll n (t^2) (height B K)≤1
  den: p*hazard (t^2)≤ceilingJ η
  rare: p*exp (-(t^2))≤toll n (t^2) (height B K)
  pr: price B t≤(sharpScale n p)^3
  cost: toll n (t^2) (height B K)≤9*height B K*sharpScale n p

section

open EmpiricalCube
variable {ι : Type*} {l : Filter ι} {N P : ι → ℕ}
variable {t : ι → ℝ} {a : ℝ} {γ : ℝ}

theorem reference_regime (nt : Tendsto N l atTop)
    (np : ∀ᶠ i in l, (N i:ℝ) ≤ (P i:ℝ)) (sm : Tendsto (scale N P) l (𝓝 0))
    (ap : 0 < a) (au : a < 1) (obs : Tendsto (fun i => referenceCDF (P i) (t i)) l (𝓝 a)) :
    (∀ᶠ i in l, 0 ≤ t i) ∧ Regime l N P (fun i => t i^2) (log (1/a)) := by
  have n0 : Tendsto (fun i => (N i:ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp nt
  have pt : Tendsto (fun i => (P i:ℝ)) l atTop := tendsto_atTop_mono' l np n0
  have lt : Tendsto (Cone.size P) l atTop := Real.tendsto_log_atTop.comp pt
  have nn := n0.eventually (eventually_gt_atTop 0)
  have pp := pt.eventually (eventually_gt_atTop 0)
  have ok : ∀ᶠ i in l, 0 ≤ t i := by
    filter_upwards [obs.eventually (lt_mem_nhds ap),pp] with i b p
    letI : NeZero (P i) := ⟨by exact_mod_cast p.ne'⟩
    by_contra! bad
    have eq : cube (p:=P i) (t i) = ∅ := by
      ext z
      exact iff_of_false (fun k => (not_le.mpr bad) ((abs_nonneg _).trans (k 0))) id
    simp [referenceCDF,eq] at b
  have lim : Tendsto (fun i => (1-tail (t i^2))^(P i)) l (𝓝 a) := by
    apply obs.congr'
    filter_upwards [ok] with i hi using normal_power (P i) hi
  have a0 : 0 < log (1/a) := Real.log_pos ((one_lt_div ap).mpr au)
  have pr := rare_power (u:=fun i => 1-tail (t i^2)) pt
    (Eventually.of_forall fun i => sub_nonneg.mpr (show tail (t i^2) ≤ 1 from measureReal_le_one)) ap lim
  simp only [sub_sub_cancel] at pr
  obtain ⟨tt,den⟩ := tail_density pt ok pr
  have rad := density_radius tt pt a0 den
  exact ⟨ok,n0,lt,sm,rad,den,rare_limit tt lt (nn.and np) den rad⟩

theorem safe_limit (B:ℝ) (kp:1≤K) (ep:0<η) (ha:a∈Icc η (1-η)) (g:Growth l N P)
    (lim:Tendsto (fun i=>referenceCDF (P i) (t i)) l (𝓝 a)):
    ∀ᶠ i in l, Safe (N i) (P i) B K η (t i):=by
  have ap:=ep.trans_le ha.1
  have au:=ha.2.trans_lt (by linarith:1-η<1)
  have hl:1≤height B K:=(constants B kp).2.2.1
  have hz:0<height B K:=by linarith
  obtain ⟨nn,u⟩:=reference_regime g.nt g.le g.small ap au lim
  have z:=g.small.const_mul (1000*(9*height B K))
  rw [mul_zero] at z
  filter_upwards [nn,g.basic,u.radius.eventually (lt_mem_nhds (by norm_num:(1:ℝ)<2)),
    u.radius.eventually (gt_mem_nhds (by norm_num:(2:ℝ)<3)),
    u.rare.eventually (gt_mem_nhds zero_lt_one),
    u.density.eventually (gt_mem_nhds (lt_add_one _)),z.eventually (gt_mem_nhds zero_lt_one),
    g.tiny (by norm_num:(0:ℝ)<1/2) B] with i nn b lo hi rare den small pr
  have lp:=b.2.2.2.1
  have lz:=zero_lt_one.trans_le lp
  have sp:=b.2.2.2.2.2
  have np:=b.2.1
  have xl : Cone.size P i≤(t i)^2:=by simpa using ((lt_div_iff₀ lz).mp lo).le
  have xu : (t i)^2≤3*Cone.size P i:=((div_lt_iff₀ lz).mp hi).le
  have cost : toll (N i) ((t i)^2) (height B K)≤9*height B K*scale N P i:=by
    have m:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) xu 2) hz.le
    apply (div_le_div_of_nonneg_right m np.le).trans_eq
    change _=9*height B K*((Cone.size P i)^2/(N i:ℝ))
    ring
  refine ⟨nn,lp.trans xl,by linarith,?_,?_,?_,cost⟩
  · have lg:=log_le_log (one_div_pos.mpr ap) (one_div_le_one_div_of_le ep ha.1)
    have j:=log_pos ((one_lt_div ap).mpr au)
    unfold ceilingJ;linarith
  · apply ((div_lt_one sp).mp rare).le.trans
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ lz.le xl 2).trans (le_mul_of_one_le_left (sq_nonneg _) hl)) np.le
  · have u:exp (-(slope B*(t i)^2))≤(decay B (P i))^2:=by
      rw [decay,←exp_nat_mul];apply exp_le_exp.mpr
      unfold exponent
      change log (P i)≤_ at xl
      norm_num;linarith [mul_le_mul_of_nonneg_left xl (slope_pos B).le]
    change 3*_≤(scale N P i)^3
    nlinarith only [u,pr,pow_pos sp 3]
end

theorem uniform_safe (B:ℝ) (kp:1≤K) (ep:0<η):
    ∃k:ℕ,∀n p:ℕ,k+2≤n→n^(k+1)≤p→sharpScale n p≤1/((k:ℝ)+1)→
    ∀t:ℝ,referenceCDF p t∈Icc η (1-η)→Safe n p B K η t:=by
  by_contra! bad
  choose N P r using bad
  choose T ha err using fun k=>(r k).2.2.2
  obtain ⟨a,ha0,φ,mono,lim⟩:=isCompact_Icc.tendsto_subseq (x:=fun i=>referenceCDF (P i) (T i)) ha
  have ft:=mono.tendsto_atTop
  have nt:Tendsto N atTop atTop:=
    tendsto_atTop_mono (fun k=>show k≤N k by have :=(r k).1;omega) tendsto_id
  have z:Tendsto (fun k:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have power k:=large_power (r k).1 (r k).2.1
  have rt:Tendsto (fun k=>log (N k)/Cone.size P k) atTop (𝓝 0):=by
    refine squeeze_zero (fun k=>?_) (fun k=>(power k).2.2) z
    have np:1≤N k:=by have :=(r k).1;omega
    have pp:=np.trans (power k).1
    exact div_nonneg (log_nonneg (by exact_mod_cast np)) (log_nonneg (by exact_mod_cast pp))
  have st:Tendsto (scale N P) atTop (𝓝 0):=squeeze_zero (fun k=>(power k).2.1.le) (fun k=>(r k).2.2.1) z
  have g:Growth atTop (N ∘ φ) (P ∘ φ):=
    ⟨nt.comp ft,Eventually.of_forall fun k=>Nat.cast_le.mpr (power (φ k)).1,rt.comp ft,st.comp ft⟩
  obtain ⟨k,b⟩:=(safe_limit B kp ep ha0 g (t:=T ∘ φ) lim).exists
  exact err (φ k) b

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 7. Conditioning on all the scales and factoring the column events -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1200000
def act (s z:Rows n p):Rows n p:=fun i j=>s i j*z i j
def column (s:Rows n p)(j:Fin p):Line n:=fun i=>s i j
def profile (s:Rows n p):Measure (Rows n p):=(arrayLaw n p).map (act s)
theorem act_meas (s:Rows n p):Measurable (act s):=by unfold act;fun_prop
instance prob_profile (s:Rows n p):IsProbabilityMeasure (profile s):=
  isProbabilityMeasure_map (act_meas s).aemeasurable

theorem rectangular (s:Rows n p) (U:Fin p→Set (Line n)) (m:∀j,MeasurableSet (U j)):
    (profile s).real {x|∀j,column x j∈U j}=
    ∏j,(iidNormal n).real (times (column s j) ⁻¹' U j):=by
  let Q:Fin p→ProbabilityMeasure ℝ:=fun _=>⟨normalRef,inferInstance⟩
  have tr:=Concentration.transpose Q n
  let V:=fun j=>times (column s j) ⁻¹' U j
  have mv (j):MeasurableSet (V j):=(m j).preimage (by unfold times;fun_prop)
  have e:MeasurableSet {x:Rows n p|∀j,column x j∈U j}:=by
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j=>(m j).preimage (by unfold column; fun_prop)
  rw [profile,measureReal_def,Measure.map_apply (act_meas _) e]
  have h:=tr.measure_preimage (MeasurableSet.univ_pi mv).nullMeasurableSet
  have g:act s ⁻¹' {x|∀j,column x j∈U j}=
      (fun x:Rows n p=>fun j i=>x i j) ⁻¹' univ.pi V:=by
    ext x;simp only [mem_preimage,mem_univ_pi,mem_setOf_eq];rfl
  rw [g]
  change ((sample (productRow Q) n) _).toReal=_
  rw [h,Measure.pi_pi,ENNReal.toReal_prod]
  rfl

theorem profile_indep (s:Rows n p) (U:Fin p→Set (Line n)) (m:∀j,MeasurableSet (U j)):
    (profile s).real {x|∀j,column x j∈U j}=
    ∏j,(profile s).real {x|column x j∈U j}:=by
  rw [rectangular s U m];apply Finset.prod_congr rfl;intro j _
  classical
  let A:=fun k=>if k=j then U j else Set.univ
  have ma(k):MeasurableSet (A k):=by unfold A;split;exact m _;exact MeasurableSet.univ
  have eq:{x:Rows n p|column x j∈U j}={x|∀k,column x k∈A k}:=by
    ext x
    simp only [mem_setOf_eq]
    constructor
    · intro h k;by_cases u:k=j
      · subst k;simpa [A] using h
      · simp [A,u]
    · intro h;simpa [A] using h j
  rw [eq,rectangular s A ma,Finset.prod_eq_single j]
  · simp [A]
  · intro i _ v;simp [A,v]
  · simp

variable [NeZero p]
theorem factors (s:Rows n p) (t:ℝ):
    Factors (profile s) {z | passes t z.1 z.2} (fittedColumn t) := by
  refine ⟨passes_meas t,?_,?_,?_⟩
  · intro j
    unfold fittedColumn
    exact measurableSet_le (by unfold score; fun_prop) measurable_const
  · intro w
    simp only [sectionAt,mem_setOf_eq,passes_iff]
    exact profile_indep s (fun _ => {z | score w z ≤ t}) (fun _ => score_meas w t)
  · intro w v
    rw [show sectionAt {z : Rows n p × (Fin n → ℝ) | passes t z.1 z.2} w ∩
        sectionAt {z | passes t z.1 z.2} v =
          {x | ∀ j, score w (fun i => x i j) ≤ t ∧ score v (fun i => x i j) ≤ t} by
        ext x; simp only [mem_inter_iff,sectionAt,mem_setOf_eq,passes_iff,forall_and]]
    exact profile_indep s (fun _ => {z | score w z ≤ t} ∩ {z | score v z ≤ t})
      (fun _ => (score_meas w t).inter (score_meas v t))

def centerCDF (s:Rows n p) (ν:ProbabilityMeasure ℝ) (t:ℝ):=
  ∫x,wildCDF ν t x ∂profile s

theorem variance_bound (s:Rows n p) (h:matching ν B) (tp:0<t):
    (∫x,errSq ν t (centerCDF s ν t) x ∂profile s)≤price B t:=by
  apply factor_variance _ (weights ν n) (factors s t) (by unfold price;positivity)
  intro i x
  simpa only [fittedColumn,mem_setOf_eq,not_le] using column_tail h tp (fun k => x k i)

theorem raw_profile (s:Rows n p) (t:ℝ):
    (profile s).real {x|maximum .absolute x≤t}=
    ∏j,doneProb (column s j) (ones n) 0 t:=by
  let A:=fun _:Fin p=>{z:Line n|ratio z (ones n)≤t}
  have m(j):MeasurableSet (A j):=measurableSet_le (by unfold ratio;fun_prop) measurable_const
  have eq:{x:Rows n p|maximum .absolute x≤t}={x|∀j,column x j∈A j}:=by
    ext x;simp [maximum_le_iff,coordScore,column,component,columnNorm,A,ratio,ones]
  rw [eq,rectangular s A m]
  simp only [doneProb,run,zero_mul,sub_zero];rfl

theorem fitted_profile (s:Rows n p)(w:Line n) (t:ℝ):
    (profile s).real {x|passes t x w}=
    ∏j,doneProb (column s j) w (1/n) t:=by
  simp only [passes_iff]
  apply (rectangular s (fun _=>{z|score w z≤t}) (fun _=>score_meas w t)).trans
  apply Finset.prod_congr rfl;intro j _
  unfold doneProb;congr 1
  ext z
  simp only [mem_preimage,mem_setOf_eq,score,run,ratio,one_div,inv_mul_eq_div]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 8. The observed law and fitted law at a deterministic threshold -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1300000
theorem prod_dist (f g:Fin p→ℝ)(hf:∀j,f j∈Icc (0:ℝ) 1)(hg:∀j,g j∈Icc (0:ℝ) 1)
    (S:Finset (Fin p)):
    |∏j∈S,f j - ∏j∈S,g j|≤∑j∈S,|f j-g j|:=by
  induction S using Finset.induction_on with
  | empty=> simp
  | @insert i S hi ih=>
    rw [Finset.prod_insert hi, Finset.prod_insert hi,Finset.sum_insert hi]
    have sf:|∏j∈S,f j|≤1:=by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _=>(hf i).1)]
      exact Finset.prod_le_one (fun i _=>(hf i).1) (fun i _=>(hf i).2)
    rw [show f i*∏j∈S,f j - g i*∏j∈S,g j =
      (f i-g i)*(∏j∈S,f j)+g i*((∏j∈S,f j)-(∏j∈S,g j)) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) sf)
      ((mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_of_nonneg (hg i).1];exact (hg i).2)).trans ih)

def priceC (η:ℝ):=20000*(ceilingJ η+1)
def scales (s:Rows n p) (K:ℝ) :Prop:=∀j,Range (column s j) K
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
    have a:=uniform_tail (scaled_frame (sc j) sw wt bu) safe.xp (constants B kp).2.2.1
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
    obtain ⟨d,l,_,_,_⟩:=constants B kp
    unfold height;nlinarith
  apply combine s sc safe kp _ _ (raw_switch n) (b:=1) (by simp [ones]) (by simpa)
  intro j
  constructor
  · apply le_trans _ (scaled_bounds (sc j) (ray (ones n) 0)).1
    rw [numerator_sq _ (raw_switch n)];simp [Cone.moment,ones]
  · have h1:0<height B K:=by linarith
    simp [trace_id,dir_id,offset,mul_nonneg h1.le (sq_nonneg t)]

def badW (s:Rows n p) (B K t:ℝ) :=
  ⋃j,{w|¬Good (column s j) w B (t^2) K}

theorem fitted_dist (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K)
    (w:Line n) (ok:w∉badW s B K t) :
    |(profile s).real {x|passes t x w}-referenceCDF p t|≤priceC η*toll n (t^2) (height B K):=by
  have good(j):Good (column s j) w B (t^2) K:=by
    by_contra a; exact ok (mem_iUnion.mpr ⟨j,a⟩)
  rw [fitted_profile]
  exact combine s sc safe kp _ _ (center_switch n) (good 0).1 (constants B kp).2.2.2.2
    fun j=>trace_close kp (sc j) safe.xp safe.sm (good j)

omit [NeZero p] in
theorem badW_bound (s:Rows n p) (sc:scales s K) (safe:Safe n p B K η t) (kp:1≤K)
    (h:matching ν B):
    (weights ν n).real (badW s B K t)≤6*toll n (t^2) (height B K):=by
  apply ((measureReal_iUnion_fintype_le _).trans
    (Finset.sum_le_sum (fun j _=>bad_size h kp (sc j) safe.xp safe.sm))).trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  linarith only [safe.rare]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 9. Compare the two conditional means to the same normal reference -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1350000
theorem badW_meas (s:Rows n p) (B K t:ℝ):MeasurableSet (badW s B K t):=by
  apply MeasurableSet.iUnion;intro j
  have u:MeasurableSet {w:Line n|∀i,|w i|≤B}:=by
    rw [setOf_forall];apply MeasurableSet.iInter;intro i
    exact measurableSet_le (by fun_prop) measurable_const
  change MeasurableSet {w| Good (column s j) w B (t^2) K}ᶜ
  apply MeasurableSet.compl
  unfold Good
  simp only [setOf_and]
  refine u.inter (MeasurableSet.inter (measurableSet_le ?_ measurable_const)
    (MeasurableSet.inter (measurableSet_le ?_ measurable_const) (measurableSet_le ?_ measurable_const)))
  all_goals simp only [Cone.moment,cross];fun_prop

theorem average {X:Type*} [MeasurableSpace X] (μ:Measure X) [IsProbabilityMeasure μ]
    {f:X→ℝ} {a b:ℝ} (fi:Integrable f μ) {E:Set X} (me:MeasurableSet E)
    (good:∀x,x∉E→|f x-a|≤b) (bad:∀x,|f x-a|≤1) (bp:0≤b):
    |(∫x,f x ∂μ)-a|≤b+μ.real E:=by
  have v:Integrable (E.indicator (fun _:X=>(1:ℝ))) μ:=(integrable_const _).indicator me
  have e:(∫x,f x ∂μ)-a=∫x,f x-a ∂μ:=by
    rw [integral_sub fi (integrable_const a),integral_const,measureReal_univ_eq_one,one_smul]
  rw [e,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono (fi.sub (integrable_const a)).norm ((integrable_const b).add v) ?_).trans_eq
  · simp only [Pi.add_apply]
    rw [integral_add (integrable_const b) v,integral_const,measureReal_univ_eq_one,one_smul,
      integral_indicator me,setIntegral_const,smul_eq_mul,mul_one]
  intro x
  simp only [Pi.add_apply,Real.norm_eq_abs]
  by_cases h:x∈E
  · rw [indicator_of_mem h];exact (bad x).trans (le_add_of_nonneg_left bp)
  · rw [indicator_of_not_mem h,add_zero];exact good x h

theorem unit_dist {a b:ℝ} (a1:a∈Icc (0:ℝ) 1) (b1:b∈Icc (0:ℝ) 1):|a-b|≤1:=
  abs_le.mpr ⟨by linarith [a1.1,b1.2],by linarith [a1.2,b1.1]⟩

def budget (B K η:ℝ):=(priceC η+6)*(9*height B K)
theorem price_nonneg (ep:0<η) (eu:η≤1):0≤priceC η:=by
  have hz:=log_nonneg ((one_le_div ep).mpr eu)
  unfold priceC ceilingJ;linarith
theorem budget_pos (B:ℝ) (kp:1≤K) (ep:0<η) (eu:η≤1):0<budget B K η:=
  mul_pos (by linarith [price_nonneg ep eu]) (by linarith [(constants B kp).2.2.1])

variable [NeZero p] [NeZero n]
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
  have hn:=zero_le_one.trans (constants B kp).2.2.1
  have tp:0≤toll n (t^2) (height B K):=by unfold toll;positivity
  have c:(priceC η+6)*toll n (t^2) (height B K)≤budget B K η*sharpScale n p:=by
    rw [budget,mul_assoc];exact mul_le_mul_of_nonneg_left safe.cost (by linarith)
  constructor
  · exact (raw_dist s sc safe kp).trans ((mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num: (0:ℝ)≤6)) tp).trans c)
  apply (average _ fi (badW_meas s B K t) (fitted_dist s sc safe kp)
    (fun _=>unit_dist ⟨measureReal_nonneg,measureReal_le_one⟩
      ⟨measureReal_nonneg,measureReal_le_one⟩) (mul_nonneg pr tp)).trans
  rw [add_mul] at c
  exact (add_le_add le_rfl (badW_bound s sc safe kp h)).trans c

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 10. From the two conditional means to the random cutoff -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1200000
variable [NeZero p]
def dev (s:Rows n p) (ν:ProbabilityMeasure ℝ) (t e:ℝ):Set (Rows n p):=
   {x|e≤|wildCDF ν t x-centerCDF s ν t|}

def delta (s:Rows n p) (ν:ProbabilityMeasure ℝ)(a:ℝ):=
  (profile s).real {x|wildSingle ν .absolute x a}-a

theorem dev_bound (s:Rows n p) (h:matching ν B) (safe:Safe n p B K η t)
    (ep:0<sharpScale n p):
    (profile s).real (dev s ν t (sharpScale n p))≤sharpScale n p:=by
  have tp:0<t:=by nlinarith [safe.nn,safe.xp]
  let μ:=profile s
  let e:=sharpScale n p
  let m:=centerCDF s ν t
  let S:=dev s ν t e
  have meas : MeasurableSet S :=
    measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const m).abs
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos ep)
  rw [show sharpScale n p*sharpScale n p^2=sharpScale n p^3 by ring]
  apply le_trans _ ((variance_bound s h tp).trans safe.pr)
  change μ.real S * e^2 ≤ ∫ x, errSq ν t m x ∂μ
  rw [←smul_eq_mul,←setIntegral_const,←integral_indicator meas]
  apply integral_mono ((integrable_const _).indicator meas) (errSq_integrable μ ν t m)
  intro x
  by_cases hx : x ∈ S
  · rw [indicator_of_mem hx,errSq,←sq_abs (wildCDF ν t x-m)]
    exact pow_le_pow_left₀ ep.le hx _
  · rw [indicator_of_not_mem hx]
    exact sq_nonneg _

theorem bracket (s:Rows n p) {a l r e b:ℝ}
    (ml:centerCDF s ν l≤a-e) (mr:a+e≤centerCDF s ν r)
    (pl:a-(profile s).real {x|maximum .absolute x≤l}≤b)
    (pr:(profile s).real {x|maximum .absolute x≤r}-a≤b)
    (vl:(profile s).real (dev s ν l e)≤e) (vr:(profile s).real (dev s ν r e)≤e):
    |delta s ν a|≤b+2*e:=by
  let μ:=profile s
  let bad:=dev s ν l e ∪ dev s ν r e
  let A:={x:Rows n p|wildSingle ν .absolute x a}
  let U:=fun t:ℝ=>{x:Rows n p|maximum .absolute x≤t}
  have mb:μ.real bad≤e+e:=(measureReal_union_le ..).trans (add_le_add vl vr)
  have bc (x:Rows n p) (ok:x∉bad):l≤fitted ν a x ∧ fitted ν a x≤r:=by
    have L:|wildCDF ν l x-centerCDF s ν l|<e:=lt_of_not_ge (fun h=>ok (Or.inl h))
    have R:|wildCDF ν r x-centerCDF s ν r|<e:=lt_of_not_ge (fun h=>ok (Or.inr h))
    exact cutoff_bracket ν x (by linarith only [(abs_lt.mp L).2,ml])
      (by linarith only [(abs_lt.mp R).1,mr])
  have inc1:U l⊆A∪bad:=by
    intro x hx
    by_cases g:x∈bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).1)
  have inc2:A⊆U r∪bad:=by
    intro x hx
    by_cases g:x∈bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).2)
  have low:=(measureReal_mono (μ:=μ) inc1).trans (measureReal_union_le ..)
  have high:=(measureReal_mono (μ:=μ) inc2).trans (measureReal_union_le ..)
  change a-μ.real (U l)≤b at pl
  change μ.real (U r)-a≤b at pr
  change |μ.real A-a|≤_
  apply abs_le.mpr;constructor <;>linarith

theorem central [NeZero n] (s:Rows n p) (sc:scales s K) (h:matching ν B) (kp:1≤K)
    (ep:0<η) (eu:η≤1) {a:ℝ} (ha:a∈Icc η (1-η)) (pos:0<sharpScale n p)
    (cen:∀t,referenceCDF p t∈Icc (η/2) (1-η/2)→Safe n p B K (η/2) t)
    (tiny:(budget B K (η/2)+1)*sharpScale n p≤η/2):
    |delta s ν a|≤(2*budget B K (η/2)+3)*sharpScale n p:=by
  let c:=budget B K (η/2)
  let d:=(c+1)*sharpScale n p
  have ep':=half_pos ep
  have eu':η/2≤1:=by linarith
  have cp:0<c:=budget_pos B kp ep' eu'
  have dp:0<d:=by unfold d;positivity
  change d≤η/2 at tiny
  have left:a-d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  have right:a+d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨l,L⟩:=(central_reference (p:=p) ep).hits _ left
  obtain ⟨r,R⟩:=(central_reference (p:=p) ep).hits _ right
  have sl:=cen l (L.symm ▸ left)
  have sr:=cen r (R.symm ▸ right)
  obtain ⟨u,v⟩:=both_means s sc sl kp h ep' eu'
  obtain ⟨w,y⟩:=both_means s sc sr kp h ep' eu'
  rw [L] at u v
  rw [R] at w y
  change |delta s ν a|≤(2*c+3)*sharpScale n p
  rw [show (2*c+3)*sharpScale n p=(2*c+1)*sharpScale n p+2*sharpScale n p by ring]
  apply bracket s _ _ _ _ (dev_bound s h sl pos) (dev_bound s h sr pos)
  all_goals unfold d c at *;linarith only [(abs_le.mp u).1,(abs_le.mp v).2,(abs_le.mp w).2,(abs_le.mp y).1]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 11. Uniformity and the product construction of iid rows -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1200000
open EmpiricalCube
/-- A dimension-uniform result conditional on the whole scale array. -/
theorem deterministic (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η≤1/2):
    ∃(k:ℕ)(C:ℝ),0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p], n^(k+1)≤p→
    ∀s:Rows n p,scales s K→∀a∈Icc η (1-η),|delta s ν a|≤C*bandRemainder n p:=by
  obtain ⟨k,u⟩:=uniform_safe B kp (half_pos ep)
  let c:=budget B K (η/2)
  have cp:0<c:=budget_pos B kp (half_pos ep) (by linarith)
  let C:=(k:ℝ)+2+(2*c+3)+(c+1)/(η/2)
  have ca:(k:ℝ)+2≤C:=by unfold C; exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have cb:2*c+3≤C:=by unfold C; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  have cc:(c+1)/(η/2)≤C:=le_add_of_nonneg_left (by positivity)
  have cz:0<C:=by unfold C;positivity
  refine ⟨k,C,cz,?_⟩
  intro n p hn hp grow s sc a ha
  have cmp:=(Cone.lower_band n p)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have unit:|delta s ν a|≤1:=unit_dist ⟨measureReal_nonneg,measureReal_le_one⟩
    ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩
  by_cases big:k+2≤n
  · have pos:=(large_power big grow).2.1
    apply le_trans _ (mul_le_mul_of_nonneg_left cmp.2 cz.le)
    by_cases sm:sharpScale n p≤1/((k:ℝ)+1)
    · by_cases ti:(c+1)*sharpScale n p≤η/2
      · exact (central s sc h kp ep (by linarith) ha pos (u n p big grow sm) ti).trans
          (mul_le_mul_of_nonneg_right cb pos.le)
      apply unit.trans
      apply le_trans _ (mul_le_mul_of_nonneg_right cc pos.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ep)]
      linarith
    apply unit.trans
    have r:=(div_lt_iff₀ (by positivity:0<(k:ℝ)+1)).mp (lt_of_not_ge sm)
    linarith [mul_le_mul_of_nonneg_right ca pos.le]
  have nk:(n:ℝ)≤(k:ℝ)+2:=by exact_mod_cast le_of_not_ge big
  apply unit.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left cmp.1 cz.le)
  rw [←mul_div_assoc,le_div_iff₀ np];linarith

def rowTimes (z:Vec p×Vec p):Vec p:=fun j=>z.1 j*z.2 j
def mix (Q:RowLaw p):RowLaw p:=
  ⟨((Q:Measure (Vec p)).prod (iidNormal p)).map rowTimes,
    isProbabilityMeasure_map (by apply Measurable.aemeasurable;unfold rowTimes;fun_prop)⟩

theorem mixture_law (Q:RowLaw p)(n:ℕ):
    MeasurePreserving (fun z:Rows n p×Rows n p=>act z.1 z.2)
      ((sample Q n).prod (arrayLaw n p)) (sample (mix Q) n):=by
  have a:=measurePreserving_arrowProdEquivProdArrow (Vec p) (Vec p) (Fin n)
    (fun _=>(Q:Measure (Vec p))) (fun _=>iidNormal p)
  have b:=a.symm (MeasurableEquiv.arrowProdEquivProdArrow (Vec p) (Vec p) (Fin n))
  have d:MeasurePreserving (fun z:Fin n→Vec p×Vec p=>fun i=>rowTimes (z i))
      (Measure.pi (fun _:Fin n=>(Q:Measure (Vec p)).prod (iidNormal p))) (sample (mix Q) n):=by
    apply measurePreserving_pi
    intro i;exact ⟨by unfold rowTimes;fun_prop,rfl⟩
  exact d.comp b

theorem scale_support (Q:RowLaw p) (n:ℕ)
    (q:∀ᵐs ∂(Q:Measure (Vec p)),Range s K):
    ∀ᵐs ∂sample Q n,scales s K:=by
  have e(i:Fin n):∀ᵐs ∂sample Q n,Range (s i) K:=by
    have a:MeasurePreserving (Function.eval i) (sample Q n) (Q:Measure (Vec p)):=by
      refine ⟨measurable_pi_apply i,?_⟩
      ext S hS
      rw [Measure.map_apply (measurable_pi_apply i) hS,←univ_pi_update_univ,sample,Measure.pi_pi]
      have point (l:Fin n):(Q:Measure (Vec p)) (Function.update (fun _:Fin n=>univ) i S l)=
          if l=i then (Q:Measure (Vec p)) S else 1:=by
        by_cases h:l=i <;> simp [h,Function.update]
      simp only [point,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    exact a.quasiMeasurePreserving.ae q
  filter_upwards [ae_all_iff.mpr e] with s hs
  exact fun j i=>hs i j

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 12. Averaging over the random scale array -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


set_option maxHeartbeats 1200000
open EmpiricalCube
variable [NeZero p]

theorem mix_error (Q:RowLaw p) (n:ℕ) {a:ℝ} (ap:0<a) (au:a<1)
    (ν:ProbabilityMeasure ℝ):
    Integrable (fun s:Rows n p=>delta s ν a) (sample Q n) ∧
    signedError ν n (mix Q) a=∫s,delta s ν a ∂sample Q n:=by
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  let E:={x:Rows n p|wildSingle ν .absolute x a}
  let F:=(fun z:Rows n p×Rows n p=>act z.1 z.2) ⁻¹' E
  have me:MeasurableSet E:=accept_measurable ν ap au
  have mp:=mixture_law Q n
  have mf:MeasurableSet F:=me.preimage mp.measurable
  obtain ⟨fi,pr⟩:=Gaussian.slice (sample Q n) (arrayLaw n p) F mf
  have e: (fun s:Rows n p=>(arrayLaw n p).real (Prod.mk s ⁻¹' F))=
      (fun s=>(profile s).real E):=by
    funext s;rw [profile,measureReal_def,measureReal_def,Measure.map_apply (act_meas _) me];rfl
  rw [e] at fi pr
  refine ⟨fi.sub (integrable_const _),?_⟩
  change (sample (mix Q) n).real E-a=∫s,(profile s).real E-a ∂sample Q n
  rw [integral_sub fi (integrable_const a),integral_const,measureReal_univ_eq_one,one_smul,←pr]
  exact congrArg (fun y:ℝ=>y-a) (congrArg ENNReal.toReal (mp.measure_preimage me.nullMeasurableSet)).symm

/-- Single wild bootstrap with centering, ordinary row multipliers, and
recomputed coordinate norms. The scale law Q is arbitrary within its support
restriction. In particular its coordinates need not be independent. -/
theorem single_scale_mixture (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃(k:ℕ)(C:ℝ),1≤k ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n^k≤p→
      ∀Q:RowLaw p,(∀ᵐs ∂(Q:Measure (Vec p)),Range s K)→
      uniformError (mix Q) (wildSingle (n:=n) ν .absolute) η ≤ C*bandRemainder n p:=by
  obtain ⟨k,C,cp,est⟩:=deterministic h kp ep eu.le
  refine ⟨k+1,C,by omega,cp,?_⟩
  intro n p hn hp grow Q q
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  apply (uniform_iff ep eu (mix Q)).mpr
  intro a ha
  obtain ⟨fi,eq⟩:=mix_error Q n (ep.trans_le ha.1) (ha.2.trans_lt (by linarith:1-η<1)) ν
  rw [eq,←Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply (integral_mono_ae fi.norm (integrable_const (C*bandRemainder n p)) ?_).trans_eq
  · rw [integral_const,measureReal_univ_eq_one,one_smul]
  filter_upwards [scale_support Q n q] with s hs
  rw [Real.norm_eq_abs]; exact est n p grow s hs a ha

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 13. Change of units and comparison with a fixed reference CDF -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


open EmpiricalCube Information
set_option maxHeartbeats 1300000
variable [NeZero p] {M m a:ℝ} {P R:RowLaw p}

/-- Closure under arbitrary positive changes of coordinate units. -/
def Family (P:RowLaw p) (K:ℝ):Prop:=
  ∃ (Q:RowLaw p) (d:Vec p), (∀j,0<d j) ∧
    (∀ᵐs ∂(Q:Measure (Vec p)),Range s K) ∧ P=Manuscript.scaledRows (mix Q) d

theorem single_units (h:matching ν B) (kp:1≤K) (ep:0<η) (eu:η<1/2):
    ∃(k:ℕ)(C:ℝ),1≤k ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n^k≤p→
      ∀P:RowLaw p,Family P K→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*bandRemainder n p:=by
  obtain ⟨k,C,hk,cp,est⟩:=single_scale_mixture h kp ep eu
  refine ⟨k,C,hk,cp,?_⟩
  rintro n p hn hp grow _ ⟨Q,d,hd,q,rfl⟩
  apply (uniform_iff ep eu _).mpr
  intro a ha
  rw [signedError_scale ν n (mix Q) d hd (ep.trans_le ha.1) (ha.2.trans_lt (by linarith:1-η<1))]
  exact (uniform_iff ep eu _).mp (est n p grow Q q) a ha

def rescale (d:Vec p) (x:Rows n p):Rows n p:=fun i=>Manuscript.coordinateScale d (x i)

omit [NeZero p] in
theorem law_bound (hp:Family P K) (E:Set (Rows n p)) (me:MeasurableSet E)
    (same:∀d:Vec p,(∀j,0<d j)→ rescale d ⁻¹' E=E) {b:ℝ}
    (bound:∀s:Rows n p,scales s K→(profile s).real E≤b):
    (sample P n).real E≤b:=by
  rcases hp with ⟨Q,d,hd,q,rfl⟩
  letI:IsProbabilityMeasure (sample Q n):=Measure.pi.instIsProbabilityMeasure _
  have law:MeasurePreserving (rescale d) (sample (mix Q) n) (sample (Manuscript.scaledRows (mix Q) d) n):=by
    apply measurePreserving_pi
    intro i
    exact ⟨measurable_pi_lambda _ (fun j=>measurable_const.mul (measurable_pi_apply j)),rfl⟩
  rw [←law.map_eq,map_measureReal_apply law.measurable me,same d hd]
  let F:=(fun z:Rows n p×Rows n p=>act z.1 z.2) ⁻¹' E
  have mp:=mixture_law Q n
  have mf:MeasurableSet F:=me.preimage mp.measurable
  obtain ⟨fi,pr⟩:=Gaussian.slice (sample Q n) (arrayLaw n p) F mf
  have ee:((sample Q n).prod (arrayLaw n p)).real F=(sample (mix Q) n).real E:=
    congrArg ENNReal.toReal (mp.measure_preimage me.nullMeasurableSet)
  rw [←ee,pr]
  apply (integral_mono_ae fi (integrable_const b) ?_).trans_eq
  · rw [integral_const,measureReal_univ_eq_one,one_smul]
  filter_upwards [scale_support Q n q] with s hs
  have y:=bound s hs
  rw [profile,map_measureReal_apply (act_meas _) me] at y;exact y

omit [NeZero p] in
theorem law_close (hp:Family P K) (E:Set (Rows n p)) (me:MeasurableSet E)
    (same:∀d:Vec p,(∀j,0<d j)→ rescale d ⁻¹' E=E) {b f:ℝ}
    (bound:∀s:Rows n p,scales s K→|(profile s).real E-f|≤b):
    |(sample P n).real E-f|≤b:=by
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  have u:(sample P n).real E≤f+b:=law_bound hp E me same fun s hs=>by linarith [(abs_le.mp (bound s hs)).2]
  have l:(sample P n).real Eᶜ≤1-f+b:=by
    apply law_bound hp Eᶜ me.compl (fun d hd=>by rw [preimage_compl,same d hd])
    intro s hs;rw [measureReal_compl me,measureReal_univ_eq_one]
    linarith [(abs_le.mp (bound s hs)).1]
  rw [measureReal_compl me,measureReal_univ_eq_one] at l
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def devRef (ν:ProbabilityMeasure ℝ) (t e:ℝ):Set (Rows n p):=
  {x|e≤|wildCDF ν t x-referenceCDF p t|}

theorem keep (d:Vec p) (hd:∀j,0<d j) (x:Rows n p) (ν:ProbabilityMeasure ℝ) (t:ℝ):
    maximum .absolute (rescale d x)=maximum .absolute x ∧ wildCDF ν t (rescale d x)=wildCDF ν t x:=by
  have score (z:Rows n p):maximum .absolute (rescale d z)=maximum .absolute z:=by
    unfold rescale; simp only [maximum,Manuscript.component_scale z d hd]
  have dr(w:Line n):weighted (centered (rescale d x)) w=rescale d (weighted (centered x) w):=by
    ext i j;simp only [rescale,weighted,centered,Manuscript.coordinateScale,← Finset.mul_sum];ring
  exact ⟨score x,by simp only [wildCDF,wild,mem_setOf_eq,dr,score]⟩

theorem ref_dev_m (ν:ProbabilityMeasure ℝ) (t e:ℝ):MeasurableSet (devRef (n:=n) (p:=p) ν t e):=
  measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const _).abs

theorem reference_bounds [NeZero n] (hp:Family P K) (h:matching ν B) (kp:1≤K)
    (ep:0<η) (eu:η≤1) (safe:Safe n p B K η t) (pos:0<sharpScale n p):
    |(sample P n).real {x|maximum .absolute x≤t}-referenceCDF p t|≤budget B K η*sharpScale n p ∧
    (sample P n).real (devRef ν t ((budget B K η+1)*sharpScale n p))≤sharpScale n p:=by
  constructor
  · refine law_close hp _ (measurableSet_le TwoRunLaws.absolute_max_measurable measurable_const)
      ?_ (fun s hs=>(both_means s hs safe kp h ep eu).1)
    intro d hd;ext x;simp only [mem_preimage,mem_setOf_eq,(keep d hd x ν t).1]
  apply law_bound hp _ (ref_dev_m ..)
  · intro d hd;ext x;simp only [mem_preimage,devRef,mem_setOf_eq,(keep d hd x ν t).2]
  intro s hs
  apply le_trans _ (dev_bound s h safe pos)
  refine measureReal_mono ?_
  intro x hx
  simp only [mem_setOf_eq,devRef,dev] at hx ⊢
  linarith only [hx,(both_means s hs safe kp h ep eu).2,
    abs_sub_le (wildCDF ν t x) (centerCDF s ν t) (referenceCDF p t)]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 14. Stability under a coupling that changes entries -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


open EmpiricalCube Information Replica
set_option maxHeartbeats 1500000
variable [NeZero p] {P R:RowLaw p} {M m:ℝ}
theorem dev_move {e:ℝ} (h:matching ν B) (tp:0≤t) (ep:0<e)
    (pair:Coupled P R m) (n:ℕ)  :
    e*(sample P n).real (devRef ν t e) ≤
      e*(sample R n).real (devRef ν t (e/2))+2*price B t*((n:ℝ)*m) := by
  obtain ⟨μ,mi,fst,snd,cm⟩:=pair
  let ξ:=Measure.pi fun _:Fin n=>μ
  let X:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).1
  let Y:=fun z:Fin n→Vec p × Vec p=>fun i=>(z i).2
  let a:=fun z:Fin n→Vec p × Vec p=>∑i,changes (z i).1 (z i).2
  have hx:MeasurePreserving X ξ (sample P n):=measurePreserving_pi _ _ (fun _=>fst)
  have hy:MeasurePreserving Y ξ (sample R n):=measurePreserving_pi _ _ (fun _=>snd)
  have ms (u):MeasurableSet (devRef (n:=n) (p:=p) ν t u):=
    measurableSet_le measurable_const ((wildCDF_measurable ν t).sub_const _).abs
  let E:=X ⁻¹' devRef ν t e
  let F:=Y ⁻¹' devRef ν t (e/2)
  have me:MeasurableSet E:=(ms _).preimage hx.measurable
  have mf:MeasurableSet F:=(ms _).preimage hy.measurable
  letI:IsProbabilityMeasure ξ:=Measure.pi.instIsProbabilityMeasure _
  have ie:=(integrable_const (μ:=ξ) e).indicator me
  have jf:=(integrable_const (μ:=ξ) e).indicator mf
  have ai:Integrable a ξ:=(count_cost cm n).1
  have pr:0≤2*price B t:=by unfold price;positivity
  have inc (z): E.indicator (fun _=>e) z ≤
      F.indicator (fun _=>e) z + 2*price B t*a z := by
    have nn:0≤2*price B t*a z:=mul_nonneg pr (Finset.sum_nonneg
      (fun i _=>(changes_bound ..).1))
    by_cases q:z∈E
    · rw [indicator_of_mem q]
      by_cases v:z∈F
      · rw [indicator_of_mem v];exact le_add_of_nonneg_right nn
      rw [indicator_of_not_mem v]
      have u:|wildCDF ν t (Y z)-referenceCDF p t|<e/2:=lt_of_not_ge v
      have d:=move_array h tp (X z) (Y z)
      change _ ≤ a z*price B t at d
      change e≤|wildCDF ν t (X z)-referenceCDF p t| at q
      linarith only [q,u,d,abs_sub_le (wildCDF ν t (X z)) (wildCDF ν t (Y z)) (referenceCDF p t)]
    rw [indicator_of_not_mem q]
    exact add_nonneg (indicator_nonneg (fun _ _=>ep.le) _) nn
  have b:=integral_mono ie (jf.add (ai.const_mul (2*price B t))) inc
  erw [integral_add jf (ai.const_mul _),integral_const_mul,integral_indicator me,
    integral_indicator mf,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul] at b
  have xe:ξ.real E=(sample P n).real (devRef ν t e):=
    congrArg ENNReal.toReal (hx.measure_preimage (ms e).nullMeasurableSet)
  have yf:ξ.real F=(sample R n).real (devRef ν t (e/2)):=
    congrArg ENNReal.toReal (hy.measure_preimage (ms _).nullMeasurableSet)
  rw [xe,yf,mul_comm _ e,mul_comm _ e] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (count_cost cm n).2 pr))


structure Neighbor (P:RowLaw p) (B K M:ℝ):Prop where
  norm:standardRows P
  fourth:momentBound P 4 M
  base:∃R:RowLaw p,Family R K ∧ standardRows R ∧ momentBound R 4 M ∧ Coupled P R (editLimit B p)

structure Window (n p:ℕ) (B K M η:ℝ):Prop where
  sm:sharpScale n p≤1
  big:cutoffLog 1 η≤log p
  size:capSize M*log p≤n
  few:editBudget B (editLimit B p) n p≤sharpScale n p^2
  safe:∀t:ℝ,referenceCDF p t∈Icc η (1-η)→Safe n p B K η t

def lossC (B K η:ℝ):=2*(budget B K η+1)+tailCost+2*scaleFactor 1 B η
theorem loss_pos (B:ℝ) (kp:1≤K) (ep:0<η) (eu:η≤1):0<lossC B K η:=by
  have c:=budget_pos B kp ep eu
  have q:=tailCost_pos
  unfold lossC scaleFactor;positivity

theorem neighboring [NeZero n] (hp:Neighbor P B K M) (h:matching ν B) (kp:1≤K) (mp:0≤M)
    (ep:0<η) (eu:η≤1) (w:Window n p B K M η) (hn:2≤n) (pos:0<sharpScale n p)
    (cent:referenceCDF p t∈Icc η (1-η)):
    |(sample P n).real {x|maximum .absolute x≤t}-referenceCDF p t|≤lossC B K η*sharpScale n p ∧
    (sample P n).real (devRef ν t (lossC B K η*sharpScale n p))≤lossC B K η*sharpScale n p:=by
  obtain ⟨R,r,stq,moq,pair⟩:=hp.base
  have ok:=w.safe t cent
  obtain ⟨bx,fr⟩:=reference_bounds r h kp ep eu ok pos
  have data:=normal_inputs n p 1
  rw [←identity_curve] at cent
  have pr:=price_decay data.1 data.2 zero_lt_one ep cent (B:=B)
  have bound:=lower_threshold data.1 data.2 zero_lt_one ep cent
  have c:=budget_pos B kp ep eu
  have l:0<scaleFactor 1 B η:=by unfold scaleFactor;positivity
  have m0:0≤(n:ℝ)*editLimit B p:=by unfold editLimit;positivity
  have tc:=tailCost_pos
  constructor
  · obtain ⟨z,zp,below,ub⟩:=tail_threshold hn mp w.big w.size bound B
    have diff:=box_difference hp.norm hp.fourth stq moq pair hn zp ok.nn below
    have g:|(sample P n).real {x|maximum .absolute x≤t}-(sample R n).real {x|maximum .absolute x≤t}|≤
        tailCost*sharpScale n p:=by
      have ev:{x:Rows n p|maximum .absolute x≤t}={x|(fun j=>component x j)∈cube t}:=by
        ext x;simp only [mem_setOf_eq,cube,maximum_le_iff,coordScore]
      rw [ev]
      apply diff.trans
      apply (mul_le_mul_of_nonneg_left ub m0).trans
      rw [←mul_assoc,mul_comm _ tailCost,mul_assoc]
      exact mul_le_mul_of_nonneg_left (w.few.trans (by nlinarith [w.sm])) tc.le
    apply (abs_sub_le _ _ _).trans ((add_le_add g bx).trans _)
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold lossC;linarith) pos.le
  · let e:=2*((budget B K η+1)*sharpScale n p)
    have ez:0<e:=by unfold e;positivity
    have es:sharpScale n p≤e:=by unfold e;nlinarith
    have el:e≤lossC B K η*sharpScale n p:=by
      unfold e lossC;rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) pos.le
    have tr:devRef (n:=n) (p:=p) ν t (lossC B K η*sharpScale n p)⊆devRef ν t e:=fun _ v=>el.trans v
    apply (measureReal_mono tr).trans
    have aux:price B t*((n:ℝ)*editLimit B p)≤scaleFactor 1 B η*sharpScale n p^2:=by
      apply (mul_le_mul_of_nonneg_right pr m0).trans
      exact (le_of_eq (by unfold editBudget;ring :
          scaleFactor 1 B η*(decay B p)^2*(n*editLimit B p)=scaleFactor 1 B η*editBudget B (editLimit B p) n p)).trans
        (mul_le_mul_of_nonneg_left w.few l.le)
    apply le_of_mul_le_mul_left _ ez
    apply (dev_move h ok.nn ez pair n).trans
    rw [show e/2=(budget B K η+1)*sharpScale n p by unfold e;ring]
    have u:1+2*scaleFactor 1 B η≤lossC B K η:=by unfold lossC;linarith
    linarith only [aux,mul_le_mul_of_nonneg_left fr ez.le,
      mul_le_mul_of_nonneg_left es (mul_nonneg l.le pos.le),
      mul_le_mul_of_nonneg_right u (mul_nonneg ez.le pos.le)]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 15. Bracketing for the perturbed law -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


open EmpiricalCube Information Replica
set_option maxHeartbeats 1500000
variable [NeZero p] {P R:RowLaw p} {M m:ℝ}
theorem uniform_window (B M:ℝ) (kp:1≤K) (ep:0<η):
    ∃k:ℕ,∀n p:ℕ,k+2≤n→n^(k+1)≤p→sharpScale n p≤1/((k:ℝ)+1)→
    Window n p B K M η:=by
  obtain ⟨d,win⟩:=uniform_safe B kp ep
  by_contra! bad
  choose N P r using bad
  have nt:Tendsto N atTop atTop:=
    tendsto_atTop_mono (fun k=>show k≤N k by have :=(r k).1;omega) tendsto_id
  have z:Tendsto (fun k:ℕ=>1/((k:ℝ)+1)) atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
  have power k:=large_power (r k).1 (r k).2.1
  have rt:Tendsto (fun k=>log (N k)/Cone.size P k) atTop (𝓝 0):=by
    refine squeeze_zero (fun k=>?_) (fun k=>(power k).2.2) z
    have np:1≤N k:=by have :=(r k).1;omega
    have pp:=np.trans (power k).1
    exact div_nonneg (log_nonneg (by exact_mod_cast np)) (log_nonneg (by exact_mod_cast pp))
  have st:Tendsto (scale N P) atTop (𝓝 0):=squeeze_zero (fun k=>(power k).2.1.le) (fun k=>(r k).2.2.1) z
  have g:Growth atTop N P:=
    ⟨nt,Eventually.of_forall fun i=>Nat.cast_le.mpr (power i).1,rt,st⟩
  obtain ⟨i,hi,hi'⟩:=((eventually_ge_atTop d).and (growth_control g zero_lt_one B M (4*η))).exists
  simp only [one_mul,show 4*η/4=η by ring,scale] at hi'
  have hn:= (r i).1
  have sm:= (r i).2.2.1
  have grow:= (r i).2.1
  have gd:N i^(d+1)≤P i:=(Nat.pow_le_pow_right (by omega:0<N i) (by omega:d+1 ≤ i+1)).trans grow
  exact (r i).2.2.2 ⟨hi'.1,hi'.2.1,hi'.2.2.1,hi'.2.2.2,win _ _ (by omega) gd
    (sm.trans (one_div_le_one_div_of_le (by positivity) (by gcongr)))⟩

theorem fixed_bracket (P:RowLaw p) {a l r e b:ℝ}
    (ml:referenceCDF p l≤a-e) (mr:a+e≤referenceCDF p r)
    (pl:a-(sample P n).real {x|maximum .absolute x≤l}≤b)
    (pr:(sample P n).real {x|maximum .absolute x≤r}-a≤b)
    (vl:(sample P n).real (devRef ν l e)≤e) (vr:(sample P n).real (devRef ν r e)≤e):
    |signedError ν n P a|≤b+2*e:=by
  let μ:=sample P n
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let bad:Set (Rows n p):=devRef ν l e ∪ devRef ν r e
  let A:={x:Rows n p|wildSingle ν .absolute x a}
  let U:=fun t:ℝ=>{x:Rows n p|maximum .absolute x≤t}
  have mb:μ.real bad≤e+e:=(measureReal_union_le ..).trans (add_le_add vl vr)
  have bc (x:Rows n p) (ok:x∉bad):l≤fitted ν a x ∧ fitted ν a x≤r:=by
    have L:|wildCDF ν l x-referenceCDF p l|<e:=lt_of_not_ge (fun h=>ok (Or.inl h))
    have R:|wildCDF ν r x-referenceCDF p r|<e:=lt_of_not_ge (fun h=>ok (Or.inr h))
    exact cutoff_bracket ν x (by linarith only [(abs_lt.mp L).2,ml])
      (by linarith only [(abs_lt.mp R).1,mr])
  have inc1:U l⊆A∪bad:=by
    intro x hx
    by_cases g:x∈bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).1)
  have inc2:A⊆U r∪bad:=by
    intro x hx
    by_cases g:x∈bad
    · exact Or.inr g
    exact Or.inl (le_trans hx (bc x g).2)
  have low:=(measureReal_mono (μ:=μ) inc1).trans (measureReal_union_le ..)
  have high:=(measureReal_mono (μ:=μ) inc2).trans (measureReal_union_le ..)
  change a-μ.real (U l)≤b at pl
  change μ.real (U r)-a≤b at pr
  change |μ.real A-a|≤_
  apply abs_le.mpr;constructor <;>linarith


theorem window_coverage [NeZero n] (hp:Neighbor P B K M) (h:matching ν B) (kp:1≤K) (mp:0≤M)
    (ep:0<η) (eu:η<1/2) (w:Window n p B K M (η/2)) (hn:2≤n) (pos:0<sharpScale n p)
    (tiny:lossC B K (η/2)*sharpScale n p≤η/2) {a:ℝ} (ha:a∈Icc η (1-η)):
    |signedError ν n P a|≤4*(lossC B K (η/2)*sharpScale n p):=by
  let d:=lossC B K (η/2)*sharpScale n p
  have ep':=half_pos ep
  have eu':η/2≤1:=by linarith
  have dp:0<d:=mul_pos (loss_pos B kp ep' eu') pos
  change d≤η/2 at tiny
  have left:a-d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  have right:a+d∈Icc (η/2) (1-η/2):=⟨by linarith [ha.1],by linarith [ha.2]⟩
  obtain ⟨l,L⟩:=(central_reference (p:=p) ep).hits _ left
  obtain ⟨r,R⟩:=(central_reference (p:=p) ep).hits _ right
  obtain ⟨u,v⟩:=neighboring hp h kp mp ep' eu' w hn pos (t:=l) (L.symm ▸ left)
  obtain ⟨y,z⟩:=neighboring hp h kp mp ep' eu' w hn pos (t:=r) (R.symm ▸ right)
  rw [L] at u
  rw [R] at y
  change |signedError ν n P a|≤4*d
  rw [show 4*d=2*d+2*d by ring]
  apply fixed_bracket P L.le R.ge _ _ v z
  · unfold d at *;linarith only [(abs_le.mp u).1]
  · unfold d at *;linarith only [(abs_le.mp y).2]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 16. Coverage and the localized signed crossing term -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


open EmpiricalCube Information SelfNormalized.ShortBand
set_option maxHeartbeats 1300000
variable {M κ β ρ b U:ℝ}

/-- Contaminations may be dependent, skewed and heavy-tailed. The coupling
is only used in the proof and never supplied to the bootstrap. -/
theorem single_neighbor (h:matching ν B) (kp:1≤K) (mp:0≤M) (ep:0<η) (eu:η<1/2):
    ∃(k:ℕ)(C:ℝ),1≤k ∧ 0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p],n^k≤p→
      ∀P:RowLaw p,Neighbor P B K M→
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*bandRemainder n p:=by
  obtain ⟨k,u⟩:=uniform_window B M kp (half_pos ep)
  let c:=lossC B K (η/2)
  have cp:0<c:=loss_pos B kp (half_pos ep) (by linarith)
  let C:=(k:ℝ)+2+4*c+c/(η/2)
  have ca:(k:ℝ)+2≤C:=by unfold C; exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have cb:4*c≤C:=by unfold C; exact le_trans (le_add_of_nonneg_left (by positivity)) (le_add_of_nonneg_right (by positivity))
  have cc:c/(η/2)≤C:=le_add_of_nonneg_left (by positivity)
  have cz:0<C:=by unfold C;positivity
  refine ⟨k+1,C,by omega,cz,?_⟩
  intro n p hn hp grow P he
  letI:IsProbabilityMeasure (sample P n):=Measure.pi.instIsProbabilityMeasure _
  apply (uniform_iff ep eu _).mpr
  intro a ha
  have cmp:=Cone.lower_band n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have unit:|signedError ν n P a|≤1:=unit_dist
    ⟨measureReal_nonneg,measureReal_le_one (μ:=sample P n)⟩
    ⟨ep.le.trans ha.1,ha.2.trans (by linarith)⟩
  by_cases big:k+2≤n
  · have pos:=(large_power big grow).2.1
    apply le_trans _ (mul_le_mul_of_nonneg_left cmp.2 cz.le)
    by_cases sm:sharpScale n p≤1/((k:ℝ)+1)
    · by_cases ti:c*sharpScale n p≤η/2
      · apply (window_coverage he h kp mp ep eu (u n p big grow sm) (by omega) pos ti ha).trans
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cb pos.le
      apply unit.trans
      apply le_trans _ (mul_le_mul_of_nonneg_right cc pos.le)
      rw [div_mul_eq_mul_div,le_div_iff₀ (half_pos ep)]
      linarith
    apply unit.trans
    have r:=(div_lt_iff₀ (by positivity:0<(k:ℝ)+1)).mp (lt_of_not_ge sm)
    linarith [mul_le_mul_of_nonneg_right ca pos.le]
  have nk:(n:ℝ)≤(k:ℝ)+2:=by exact_mod_cast le_of_not_ge big
  apply unit.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left cmp.1 cz.le)
  rw [←mul_div_assoc,le_div_iff₀ np];linarith

def Covered (d:ℕ→ℕ) (k n:ℕ) (P:RowLaw p) (B M κ K b ρ U:ℝ):Prop:=
  (p≤d n ∧ Data 1 M κ K b ρ n P) ∨ (n^k≤p ∧ (Family P U ∨ Neighbor P B U M))

/-- At small dimensions the full original data class is allowed. At large
dimensions the uniform rate here is restricted to the two stated families. -/
theorem combined (h:Parameters ν B η β M κ K b ρ) (up:1≤U):
    ∃(d:ℕ→ℕ)(k:ℕ)(C:ℝ),Monotone d ∧ Tendsto d atTop atTop ∧ 1≤k ∧ 0<C ∧
      ∀ (n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p), Covered d k n P B M κ K b ρ U →
      uniformError P (wildSingle (n:=n) ν .absolute) η≤C*bandRemainder n p:=by
  obtain ⟨d,dm,dt,small⟩:=growing_data h
  obtain ⟨k,A,ka,ap,units⟩:=single_units h.weights up h.eta_pos h.eta_lt
  obtain ⟨j,F,kf,fp,neighbor⟩:=single_neighbor h.weights up h.moment h.eta_pos h.eta_lt
  refine ⟨d,k+j,1+A+F,dm,dt,by omega,by positivity,?_⟩
  intro n p hn hp P hc
  have np:=NeZero.pos n
  have bp:0≤bandRemainder n p:=by unfold bandRemainder;positivity
  rcases hc with ⟨le,data⟩|⟨big,hp'|hp'⟩
  · exact (small n p le P data).trans (le_mul_of_one_le_left bp (by linarith))
  · have y:n^k≤p:=(Nat.pow_le_pow_right np (by omega:k≤k+j)).trans big
    exact (units n p y P hp').trans (mul_le_mul_of_nonneg_right (by linarith) bp)
  · have y:n^j≤p:=(Nat.pow_le_pow_right np (by omega:j≤k+j)).trans big
    exact (neighbor n p y P hp').trans (mul_le_mul_of_nonneg_right (by linarith) bp)

/-- A bound on the signed crossing term at the actual conditional quantile. -/
theorem signed_crossing (h:Parameters ν B η β M κ K b ρ) (up:1≤U):
    ∃ (d:ℕ→ℕ)(k:ℕ)(C S:ℝ),Monotone d ∧ Tendsto d atTop atTop ∧ 1≤k ∧ 0<C ∧ 0<S ∧
      ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ),
      Data S M κ K b ρ n P → (∀i j,(∑l,A i l*A j l)=correl P i j) →
      (p≤d n ∨ (n^k≤p ∧ (Family P U ∨ Neighbor P B U M))) →
      ∀a∈Icc η (1-η),|nearCross ν n P A a (η/2)|≤C*relaxed n p:=by
  obtain ⟨d,k,C,dm,dt,hk,cp,est⟩:=combined h up
  obtain ⟨J,T,jp,tp,expansion⟩:=at_half h
  refine ⟨d,k,J+4*C,max T 1,dm,dt,hk,by positivity,tp.trans_le (le_max_left ..),?_⟩
  intro n p hn hp P A data fac hc a ha
  have win:Covered d k n P B M κ K b ρ U:=
    hc.imp (fun low=>⟨low,data.restrict (le_max_right ..)⟩) id
  have x:=expansion n p P A (data.restrict (le_max_left ..)) fac a ha
  have y:=((uniform_iff h.eta_pos h.eta_lt P).mp (est n p P win) a ha).trans
    (mul_le_mul_of_nonneg_left (relaxed_dominates n p) cp.le)
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp x).1,(abs_le.mp x).2,(abs_le.mp y).1,(abs_le.mp y).2]

end SelfNormalized.WildCube.ScaleMix
end
end

/-! ## 17. Signed imbalance and reduction of the unrestricted problem -/

section
open MeasureTheory ProbabilityTheory Set Filter Real
open scoped BigOperators ENNReal Topology RealInnerProductSpace
noncomputable section
namespace SelfNormalized.WildCube.ScaleMix
open Experiments Specification PositiveScalar Gaussian Concentration Cone
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ} {B t η H K x L : ℝ}


open EmpiricalCube SelfNormalized.ShortBand Observed
set_option maxHeartbeats 1250000
variable {M κ β ρ b U:ℝ}

/-- Conditions already handled in the original data class. -/
def regimes (d:ℕ→ℕ) (k n:ℕ) (P:RowLaw p) (B M U:ℝ):Prop:=
  p≤d n ∨ (n^k≤p ∧ (Family P U ∨ Neighbor P B U M))

theorem balance_proved (h:Parameters ν B η β M κ K b ρ) (up:1≤U):
    ∃ (d:ℕ→ℕ)(k:ℕ)(C:ℝ),Monotone d ∧ Tendsto d atTop atTop ∧ 1≤k ∧ 0<C ∧
      ∀(n p:ℕ)[NeZero n][NeZero p] (P:RowLaw p), Data 1 M κ K b ρ n P →
      regimes d k n P B M U → ∀a∈Icc η (1-η),
      |Calibration.imbalance ν P n a|≤C*bandRemainder n p:=by
  obtain ⟨d,k,C,dm,dt,hk,cp,est⟩:=combined h up
  have cz:0<Calibration.cost ρ:=one_div_pos.mpr (by linarith [h.gap_hi])
  refine ⟨d,k,Calibration.cost ρ+C,dm,dt,hk,add_pos cz cp,?_⟩
  intro n p hn hp P data rg a ha
  have win:Covered d k n P B M κ K b ρ U:=Or.imp (fun low=>⟨low,data⟩) id rg
  have x:=(Calibration.bound h zero_lt_one data ha).trans
    (mul_le_mul_of_nonneg_left (Cone.lower_band n p).1 cz.le)
  rw [abs_sub_comm] at x
  rw [add_mul]
  exact triangle_bound x ((uniform_iff h.eta_pos h.eta_lt P).mp (est n p P win) a ha)

/-- This is a proposition, not an assumption of the proved coverage results.
It restricts the signed imbalance question to the complement of regimes. -/
def Outside (d:ℕ→ℕ) (k:ℕ) (r:ℕ→ℕ→ℝ) (ν:ProbabilityMeasure ℝ)
    (B η β M κ K b ρ U:ℝ):Prop:=
  ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀ (n p:ℕ)[NeZero n][NeZero p], (p:ℝ)≤exp ((n:ℝ)^β) →
    ∀P:RowLaw p,Data S M κ K b ρ n P → ¬regimes d k n P B M U →
    ∀a∈Icc η (1-η), |Calibration.imbalance ν P n a|≤C*r n p

theorem remaining_iff (h:Parameters ν B η β M κ K b ρ) (up:1≤U):
    ∃(d:ℕ→ℕ)(k:ℕ),Monotone d ∧ Tendsto d atTop atTop ∧ 1≤k ∧
      (Upper bandRemainder ν η β M κ K b ρ ↔ Outside d k bandRemainder ν B η β M κ K b ρ U) ∧
      (Upper relaxed ν η β M κ K b ρ ↔ Outside d k relaxed ν B η β M κ K b ρ U):=by
  obtain ⟨d,k,A,dm,dt,hk,ap,known⟩:=balance_proved h up
  have join (r:ℕ→ℕ→ℝ) {L:ℝ} (lp:0<L)
      (le:∀(n p:ℕ)[NeZero n][NeZero p],bandRemainder n p≤L*r n p):
      Calibration.Balance r ν η β M κ K b ρ ↔ Outside d k r ν B η β M κ K b ρ U:=by
    constructor
    · rintro ⟨C,S,cp,sp,H⟩;exact ⟨C,S,cp,sp,fun n p _ _ dim P data _=>H n p dim P data⟩
    rintro ⟨C,S,cp,sp,H⟩
    refine ⟨A*L+C,max 1 S,by positivity,zero_lt_one.trans_le (le_max_left ..),?_⟩
    intro n p hn hp dim P data a ha
    have rp:0≤r n p:=nonneg_of_mul_nonneg_right
      (le_trans (by unfold bandRemainder;positivity) (le n p)) lp
    by_cases good:regimes d k n P B M U
    · apply (known n p P (data.restrict (le_max_left ..)) good a ha).trans
      apply (mul_le_mul_of_nonneg_left (le n p) ap.le).trans
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right cp.le) rp
    apply (H n p dim P (data.restrict (le_max_right ..)) good a ha).trans
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) rp
  refine ⟨d,k,dm,dt,hk,?_,?_⟩
  · exact (Calibration.reduction h (fun n p _ _=>(Cone.lower_band n p).1)).trans
      (join bandRemainder zero_lt_one (by intros;simp))
  exact (Calibration.relaxed_iff h).trans (join relaxed (by norm_num:(0:ℝ)<4) relaxed_dominates)

end SelfNormalized.WildCube.ScaleMix
end
end
