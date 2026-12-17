import CorrectedRowCovariance
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalCube
variable {Ω:Type*}[MeasurableSpace Ω]{p:ℕ}

def rawBase (X:Ω→Vec p)(t:Vec p)(w:Ω)(j:Fin p):ℝ:=(t j/2)*(X w j^2-1)
def rawScore (X:Ω→Vec p)(t:Vec p)(h:ℝ)(w:Ω)(j:Fin p):ℝ:=trialRow h 1 (t j) (fun y=>X y j) w
def rawCovPrice (μ:Measure Ω)(X:Ω→Vec p)(t:Vec p)(i j:Fin p):ℝ:=
  (t j/2)*thirdRow μ X i j j+(t i/2)*thirdRow μ X j i i

theorem raw_cov_first (μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(xt:∀j,MemLp (fun z=>X z j) ∞ μ)
    (mean:∀i,∫z,X z i ∂μ=0)(t:Vec p)(i j:Fin p):
    covFirst μ X (rawBase X t) i j=rawCovPrice μ X t i j:=by
  let V:=fun (i j:Fin p)(w:Ω)=>X w i*X w j*X w j
  have iv(i j):Integrable (V i j) μ:=by
    have z:MemLp (V i j) ∞ μ:=(xt j).mul' (show MemLp (fun w=>X w i*X w j) ∞ μ from (xt j).mul' (xt i))
    exact z.integrable le_top
  have id(w):X w i*rawBase X t w j+rawBase X t w i*X w j=(t j/2)*(V i j w-X w i)+(t i/2)*(V j i w-X w j):=by
    dsimp [rawBase,V];ring
  unfold covFirst rawCovPrice;simp_rw [id]
  have xi(j):Integrable (fun z=>X z j) μ:=(xt j).integrable le_top
  rw [integral_add (f:=fun w=>(t j/2)*(V i j w-X w i)) (g:=fun w=>(t i/2)*(V j i w-X w j)) (((iv i j).sub (xi i)).const_mul _) (((iv j i).sub (xi j)).const_mul _),
    integral_const_mul,integral_const_mul,integral_sub (iv i j) (xi i),integral_sub (iv j i) (xi j),mean,mean,sub_zero,sub_zero];rfl

theorem raw_score_covariance_uniform {T K U:ℝ}(tp:0≤T)(kp:0<K):
    ∃C:ℝ,0≤C ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)(diag:∀j,∫w,(X w j)^2 ∂μ=1)
    (t:Vec p)(bd:∀j,|t j|≤T),
    let B:=rawScore X t h;let β:=h^2*(∫z,r z^4 ∂μ)
    (∀j,∫w,B w j ∂μ=0) ∧ (∀i j,|secondRow μ B i j-secondRow μ X i j+h*rawCovPrice μ X t i j|≤C*β) ∧
    (∀i j k,h*|thirdRow μ B i j k-thirdRow μ X i j k|≤C*β):=by
  let C:=max (T^2+2*T*(1+K)) (3*T*(1+T*U)^2)
  refine ⟨C,(show 0≤T^2+2*T*(1+K) by positivity).trans (le_max_left ..),?_⟩
  intro Ω _ μ _ X r mx mr h hp rx cap e2 mean diag t bd B β
  let Q:=rawBase X t
  have rp(w):0≤r w:=zero_le_one.trans (rx w).1
  have rmax(w):r w≤U/h:=(le_div_iff₀ hp).2 (by simpa [mul_comm] using cap w)
  have xx(w)(j):|X w j|≤r w:=(abs_coord _ _).trans (rx w).2
  have xm:∀j,MemLp (fun w=>X w j) ∞ μ:=fun j=>MemLp.of_bound (((measurable_pi_apply j).comp mx).aestronglyMeasurable)
    (U/h) (ae_of_all _ (fun w=>(xx w j).trans (rmax w)))
  have qm:Measurable Q:=by apply measurable_pi_lambda;intro j;dsimp only [Q,rawBase];fun_prop
  have bm:Measurable B:=by apply measurable_pi_lambda;intro j;dsimp only [B,rawScore,trialRow];fun_prop
  have eq(w)(j):B w j=X w j-h*Q w j:=by dsimp [B,Q,rawBase,rawScore,trialRow];ring
  have qb(w)(j):|Q w j|≤T*r w^2:=by
    have xs:=pow_le_pow_left₀ (abs_nonneg _) (xx w j) 2;rw [sq_abs] at xs
    have z:|X w j^2-1|≤2*r w^2:=by
      rw [abs_le];constructor <;>nlinarith only [xs,sq_nonneg (X w j),one_le_pow₀ (n:=2) (rx w).1]
    change |t j/2*(X w j^2-1)|≤_;rw [abs_mul,abs_div];norm_num
    nlinarith only [mul_le_mul (div_le_div_of_nonneg_right (bd j) (by norm_num:(0:ℝ)≤2)) z (abs_nonneg _) (by positivity:0≤T/2)]
  have qt(j):MemLp (fun w=>Q w j) ∞ μ:=MemLp.of_bound (((measurable_pi_apply _).comp qm).aestronglyMeasurable) (T*(U/h)^2)
    (ae_of_all _ (fun w=>(qb w j).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rp _) (rmax _) _) tp)))
  have bt(j):MemLp (fun w=>B w j) ∞ μ:=by simp_rw [eq];exact (xm j).sub ((qt j).const_mul h)
  have delta(w)(j):|B w j-X w j|≤T*h*r w^2:=by
    rw [eq,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (qb w j) hp.le).trans_eq (by ring)
  have rest(w)(j):|B w j-X w j+h*Q w j|≤T*h^2*(r w^3+(∫z,r z^3 ∂μ)*r w^2):=by
    rw [eq,sub_right_comm,sub_self,zero_sub,neg_add_cancel,abs_zero]
    have e:0≤∫z,r z^3 ∂μ:=integral_nonneg (fun z=>pow_nonneg (rp z) _);have pr:=rp w;positivity
  obtain ⟨a1,a2⟩:=affine_moment_transfer μ r X B Q mr mx bm qm hp tp kp (fun w=>(rx w).1) cap xx e2 delta rest
  obtain ⟨d1,d2⟩:=decode_score_integrals μ X B Q xm bt qt h
  have be:0≤β:=mul_nonneg (sq_nonneg _) (integral_nonneg (fun w=>pow_nonneg (rp w) _))
  have xi(j):Integrable (fun w=>X w j) μ:=(xm j).integrable le_top
  have x2(j):Integrable (fun w=>X w j^2) μ:=by
    simp only [pow_two];exact (show MemLp (fun z=>X z j*X z j) ∞ μ from (xm j).mul' (xm j)).integrable le_top
  refine ⟨?_,?_,?_⟩
  · intro j;simp_rw [eq];rw [integral_sub (xi j) (((qt j).integrable le_top).const_mul _),integral_const_mul,mean]
    dsimp only [Q,rawBase];rw [integral_const_mul,integral_sub (x2 j) (integrable_const _),diag,integral_const,measureReal_univ_eq_one,one_smul];ring
  · intro i j;have v:=a1 i j;rw [d1,raw_cov_first μ X xm mean] at v
    exact v.trans ((le_of_eq (mul_assoc ..)).trans (mul_le_mul_of_nonneg_right (le_max_left ..) be))
  · intro i j k;have v:=a2 i j k;rw [d2] at v
    exact v.trans ((le_of_eq (mul_assoc ..)).trans (mul_le_mul_of_nonneg_right (le_max_right ..) be))

theorem raw_score_covariance {T K U:ℝ}(tp:0≤T)(kp:0<K):
    ∃C:ℝ,0≤C ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec p)(r:Ω→ℝ)(mx:Measurable X)
    (mr:Measurable r){h:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(mean:∀j,∫w,X w j ∂μ=0)(diag:∀j,∫w,(X w j)^2 ∂μ=1)
    (t:Vec p)(bd:∀j,|t j|≤T),
    let B:=rawScore X t h;let β:=h^2*(∫z,r z^4 ∂μ)
    (∀j,∫w,B w j ∂μ=0) ∧ (∀i j,|secondRow μ B i j-secondRow μ X i j+h*rawCovPrice μ X t i j|≤C*β) ∧
    (∀i j k,h*|thirdRow μ B i j k-thirdRow μ X i j k|≤C*β):=by
  obtain ⟨J,jp,run⟩:=raw_score_covariance_uniform (p:=p) (U:=U) tp kp
  exact ⟨J,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.raw_score_covariance
