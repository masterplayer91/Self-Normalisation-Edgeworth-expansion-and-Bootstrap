import FixedDesmoothing
noncomputable section
namespace SelfNormalized.FixedDimension
open ShiftedInversion GaussianOrthant MeasureTheory Real Set ProbabilityTheory
open scoped BigOperators
theorem bounded_tilt_inversion {k:ℕ} {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (ν:Measure Λ) [IsProbabilityMeasure ν]
    (w:Ω→ℝ) (v:Λ→ℝ) (X:Ω→V k) (Y:Λ→V k)
    (hw:Measurable w) (hv:Measurable v) (iw:Integrable w μ) (iv:Integrable v ν)
    (hx:Measurable X) (hy:Measurable Y) (t:V k) (strict:Fin k→Bool)
    {σ T b:ℝ} (hs:0<σ) (hmax: -T≤∑i,t i) (bp:0≤b)
    (im:Integrable (fun x=>w x*exp (ShiftedInversion.dot 1 (X x))) μ) (in_:Integrable (fun x=>v x*exp (ShiftedInversion.dot 1 (Y x))) ν)
    (fourier:(sqrt (2*π)*σ)⁻¹^k*(∫z,‖transform μ w X 1 (σ⁻¹ • z)-transform ν v Y 1 (σ⁻¹ • z)‖ ∂freq k) ≤ b) :
    let S:={y:V k | ∀i,if strict i then t i<y i else t i≤y i}
    |(∫y in S,density σ μ w X y)-(∫y in S,density σ ν v Y y)|≤exp (σ^2*k/2)*b*exp T :=by
  intro S
  let f:=density σ μ w X;let g:=density σ ν v Y
  have fi:=smoothed_event_integrable hs μ w X hw iw hx
  have gi:=smoothed_event_integrable hs ν v Y hv iv hy
  have point (y:V k): |f y-g y|≤(exp (σ^2*k/2)*b)*exp (-(∑i,y i)):=by
    have I:=bandwidth_comparison hs μ ν w v X Y 1 y hw hv hx hy im in_
    have a:ShiftedInversion.dot 1 y=∑i,y i:=by simp [ShiftedInversion.dot]
    have aa:ShiftedInversion.dot (1:V k) 1=(k:ℝ):=by simp [ShiftedInversion.dot]
    rw [a,aa,exp_add] at I
    have h:=mul_le_mul_of_nonneg_left fourier (show 0≤exp (-(∑i,y i))*exp (σ^2*k/2) by positivity)
    dsimp [f,g];nlinarith only [I,h]
  have mf:MeasurableSet (orthant t):=by
    have e:orthant t=univ.pi (fun i=>Ici (t i)):=by ext x;simp [orthant];rfl
    rw [e];exact MeasurableSet.univ_pi fun _=>measurableSet_Ici
  change |(∫y in {y:V k|∀i,if strict i then t i<y i else t i≤y i},f y)-(∫y in {y:V k|∀i,if strict i then t i<y i else t i≤y i},g y)|≤_
  rw [mixed_density_integral,mixed_density_integral,←integral_sub fi.restrict gi.restrict]
  apply abs_integral_le_integral_abs.trans
  have G:=orthant_exp t
  apply (setIntegral_mono_on (fi.sub gi).abs.restrict (G.1.const_mul _) mf (fun y _=>point y)).trans
  rw [integral_const_mul,G.2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith only [hmax]
open ProjectedSandwich
private theorem fixed_noise_shift {k:ℕ} (s:Fin k→Bool)(t:ShiftedInversion.V k)(σ b:ℝ)(x:ShiftedInversion.V k):
    noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b x =
      (freq k).real {z | x+σ • z ∈ event s (fun j=>t j-b)} :=by
  unfold noisy
  apply congrArg (fun S=>(freq k).real S)
  ext u
  change (∀i,WildFourier.face _ _ _) ↔ (∀i,WildFourier.face _ _ _)
  apply forall_congr';intro j
  change WildFourier.face (s j) (t j) (x j+(σ*u j+b)) ↔ WildFourier.face (s j) (t j-b) (x j+σ*u j)
  cases s j <;> simp only [WildFourier.face,Bool.false_eq_true,↓reduceIte] <;> constructor <;> intro h <;> linarith

theorem bounded_corner_desmooth {k:ℕ} (P G : Measure (ShiftedInversion.V k)) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (gm : ∀j,G.map (fun x=>x j)=gaussianReal 0 1) (g : ShiftedInversion.V k→ℝ) (hm : Measurable g) (hg : MemLp g 2 G)
    (t : ShiftedInversion.V k) (s : Fin k→Bool) {d σ T b:ℝ}
    (dp:0<d)(sp:0<σ)(corner: -T≤∑j,t j)(bp:0≤b)(kd:(k:ℝ)*d≤1/2)
    (im:Integrable (fun x=>exp (ShiftedInversion.dot 1 x)) P)
    (ig:Integrable (fun x=>g x*exp (ShiftedInversion.dot 1 x)) G)
    (fourier:(sqrt (2*π)*σ)⁻¹^k*(∫z,‖transform P (fun _=>1) id 1 (σ⁻¹ • z)-transform G g id 1 (σ⁻¹ • z)‖ ∂freq k) ≤ b) :
    let τ:=(k:ℝ)*σ^2/d^2
    |P.real (event s t) - ∫x in event s t,g x ∂G| ≤
      exp (σ^2*k/2)*b*exp (T+1)+τ+
      sqrt (∫x,(g x)^2 ∂G)*(sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d))+τ) :=by
  intro τ
  let B:=exp (σ^2*k/2)*b*exp (T+1)
  let z:=fun j (x:ShiftedInversion.V k)=>σ*x j
  have rz(j):Measurable (z j):=measurable_const.mul (measurable_pi_apply j)
  have dr:=remove_noise P G (freq k) gm g hg z rz s t dp.le B
  have tau': (freq k).real {y | ∃ j,d < |z j y|}≤τ:=noise_tail dp
  have cut: sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))≤sqrt ((k:ℝ)*(4*(sqrt (2*π))⁻¹*d)):=by
    apply sqrt_le_sqrt;apply (min_le_right _ _).trans_eq;ring
  apply le_trans (dr ?_)
  · exact add_le_add (add_le_add_left tau' _) (mul_le_mul_of_nonneg_left (add_le_add cut tau') (sqrt_nonneg _))
  intro b' hb
  have up:b'≤d:=by
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hb
    rcases hb with e|e <;> rw [e] <;> linarith
  have charge: -(T+1)≤∑j,(t j-b'):=by
    simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith only [kd,mul_le_mul_of_nonneg_left up (Nat.cast_nonneg k),corner]
  have ref:=bounded_tilt_inversion P G (fun _=>1) g id id measurable_const hm (integrable_const 1)
    (hg.integrable (by norm_num)) measurable_id measurable_id (fun j=>t j-b') s sp charge bp
    (by simpa using im) ig fourier
  let S:=event s (fun j=>t j-b')
  have mS:MeasurableSet S:=by
    simp only [S,event,setOf_forall];apply MeasurableSet.iInter;intro i
    cases s i
    · exact measurableSet_le measurable_const (measurable_pi_apply i)
    · exact measurableSet_lt measurable_const (measurable_pi_apply i)
  have p1:=smoothed_event_bandwidth sp P (fun _=>1) id measurable_const (integrable_const 1) measurable_id S mS
  have p2:=smoothed_event_bandwidth sp G g id hm (hg.integrable (by norm_num)) measurable_id S mS
  change |(∫x,noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂P)-(∫x,g x*noisy (freq k) (fun j (z:ShiftedInversion.V k)=>σ*z j) s t b' x ∂G)|≤B
  simp_rw [fixed_noise_shift]
  simp only [id_eq,one_mul,S] at p1 p2
  rw [p1,p2]
  exact ref

#print axioms bounded_corner_desmooth
end SelfNormalized.FixedDimension
