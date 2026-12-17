import ActualTwoLevels
import TrueQuarticCubeModel
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalReservoir EmpiricalCube EmpiricalCalibration PolynomialBandShift
open TrueBoundedComponent EmpiricalMoments OrdinaryCLT
open EmpiricalFrequency (liftedPhase)

structure NativeInputs {p n q d:ℕ}(P:RowLaw p)(F:Frame p q d)(X:Vec p→Vec p)
    (A:Matrix (Fin p) (Fin p) ℝ)(B b G ρ κ K β:ℝ):Prop where
  measurable:Measurable X
  law:(P:Measure (Vec p)).map X=P
  factor:A*A.transpose=correl P
  centered:∀j,∫x,X x j ∂(P:Measure (Vec p))=0
  gram:∀i j,(∫x,X x i*X x j ∂(P:Measure (Vec p)))=(A*A.transpose) i j
  diag:∀i,(A*A.transpose) i i=1
  spectrum:∀w:Vec p,κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w
  envelope:∀x,1≤1+‖X x‖ ∧ (sqrt (n:ℝ))⁻¹*(1+‖X x‖)≤B ∧ ‖X x‖≤1+‖X x‖
  beta:(n:ℝ)⁻¹≤β
  second:(∫x,(1+‖X x‖)^2 ∂(P:Measure (Vec p)))≤2+2*(p:ℝ)
  fourth:(sqrt (n:ℝ))⁻¹^2*(∫x,(1+‖X x‖)^4 ∂(P:Measure (Vec p)))≤β
  window:∀t∈band b G,‖∫x,phase F t (X x) ∂(P:Measure (Vec p))‖≤ρ

/-- A primitive native source for any finite-band parent, including the
empirical fitted parent. The upper frequency G is arbitrary in this result. -/
theorem native_bounded_parent {p n q d:ℕ}[NeZero p][NeZero n](Q:RowLaw p)
    {D M κ K b G ρ:ℝ}(dp:0≤D)(kp:0<κ)(F:Frame p q d)
    (std:standardRows Q)(mom:momentBound Q 4 M)(sp:spectralBounds Q κ K)
    (g:localBand F Q b G ρ)(cap:∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n):
    let X:=capRow (p:=p) (D*sqrt n)
    ∃A:Matrix (Fin p) (Fin p) ℝ,NativeInputs (n:=n) Q F X A (1+D) b G ρ κ K (8*(1+p*M)/(n:ℝ)):=by
  let μ:Measure (Vec p):=Q
  intro X
  haveI:IsProbabilityMeasure μ:=Q.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have xm:Measurable X:=measurable_capRow _
  have eq:X=ᵐ[μ]id:=by filter_upwards [cap] with x cx;simp [X,capRow,cx]
  have mapid:μ.map X=μ:=by rw [Measure.map_congr eq,Measure.map_id]
  have supp(x):(sqrt (n:ℝ))⁻¹*‖X x‖≤D:=by
    dsimp only [X,capRow];split
    · rename_i hx;exact (mul_le_mul_of_nonneg_left hx (inv_pos.mpr rp).le).trans_eq (by field_simp)
    · simpa using dp
  have hmean (j):(∫x,X x j ∂μ)=0:=(integral_congr_ae (eq.mono (fun _ v=>congrFun v j))).trans (std j).1
  obtain ⟨A,fa⟩:=population_factor Q kp.le sp
  have hcov(i j):(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j:=by
    rw [fa];apply integral_congr_ae;filter_upwards [eq] with x hx;rw [hx];rfl
  have dA(i):(A*A.transpose) i i=1:=by rw [fa];exact (std i).2
  have sA(w:V p):κ*rowEnergy w≤GaussianOrthant.bil (A*A.transpose) w w ∧ GaussianOrthant.bil (A*A.transpose) w w≤K*rowEnergy w:=by
    rw [fa];simpa only [rowEnergy,GaussianOrthant.bil,←mul_assoc] using sp w
  have m2:(∫x,‖X x‖^2 ∂μ)≤p:=by
    have e:(∫x,‖X x‖^2 ∂μ)=(∫x:Vec p,‖x‖^2 ∂μ):=integral_congr_ae (eq.mono (fun x hx=>congrArg (fun v:Vec p=>‖v‖^2) hx))
    rw [e];simpa only [rpow_two,mul_one] using (norm_moment Q (q:=2) (by norm_num) (variance_one_budget Q std)).2
  have m4:(∫x,‖X x‖^4 ∂μ)≤p*M:=by
    have e:(∫x,‖X x‖^4 ∂μ)=(∫x:Vec p,‖x‖^4 ∂μ):=integral_congr_ae (eq.mono (fun x hx=>congrArg (fun v:Vec p=>‖v‖^4) hx))
    rw [e];simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] using (norm_moment Q (q:=4) (by norm_num) mom).2
  have h1:(sqrt (n:ℝ))⁻¹≤1:=(inv_le_one₀ rp).mpr (by simpa using sqrt_le_sqrt (by exact_mod_cast NeZero.one_le: (1:ℝ)≤n))
  have im(k:ℕ):Integrable (fun x=>‖X x‖^k) μ:=by
    apply (integrable_const (μ:=μ) ((D*sqrt (n:ℝ))^k)).mono' (xm.norm.pow_const k).aestronglyMeasurable
    filter_upwards [cap,eq] with x hx hq
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hq];exact pow_le_pow_left₀ (norm_nonneg _) hx k
  have ir(k:ℕ):Integrable (fun x=>(1+‖X x‖)^k) μ:=by
    apply (integrable_const (μ:=μ) ((1+D*sqrt (n:ℝ))^k)).mono' ((measurable_const.add xm.norm).pow_const k).aestronglyMeasurable
    filter_upwards [cap,eq] with x hx hq
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),hq];exact pow_le_pow_left₀ (by positivity) (add_le_add_left hx 1) k
  refine ⟨A,xm,mapid,fa,hmean,hcov,dA,sA,?_,?_,?_,?_,?_⟩
  · intro x
    have hs:=supp x
    constructor
    · linarith only [norm_nonneg (X x)]
    constructor
    · linarith only [hs,h1]
    · linarith
  · rw [inv_eq_one_div];apply div_le_div_of_nonneg_right _ np.le
    have g:0≤∫x,‖X x‖^4 ∂μ:=integral_nonneg (fun x=>by positivity);linarith only [m4,g]
  · have z:=integral_mono (ir 2) (((integrable_const (μ:=μ) (1:ℝ)).add (im 2)).const_mul 2)
      (fun x=>show (1+‖X x‖)^2≤2*(1+‖X x‖^2) by nlinarith only [sq_nonneg (1-‖X x‖)])
    change (∫x,(1+‖X x‖)^2 ∂μ)≤∫x,2*(1+‖X x‖^2) ∂μ at z
    rw [integral_const_mul,integral_add (integrable_const _) (im 2),integral_const,measureReal_univ_eq_one,one_smul] at z
    linarith only [z,m2]
  · have quad(x:Vec p):(1+‖X x‖)^4≤8*(1+‖X x‖^4):=by
      have p:(1+‖X x‖)^2≤2*(1+‖X x‖^2):=by nlinarith only [sq_nonneg (1-‖X x‖)]
      nlinarith only [pow_le_pow_left₀ (sq_nonneg _) p 2,sq_nonneg (1-‖X x‖^2)]
    have z:=integral_mono (ir 4) (((integrable_const (μ:=μ) (1:ℝ)).add (im 4)).const_mul 8) quad
    change (∫x,(1+‖X x‖)^4 ∂μ)≤∫x,8*(1+‖X x‖^4) ∂μ at z
    rw [integral_const_mul,integral_add (integrable_const _) (im 4),integral_const,measureReal_univ_eq_one,one_smul] at z
    rw [inv_pow,sq_sqrt np.le,inv_mul_eq_div];apply div_le_div_of_nonneg_right _ np.le
    linarith only [z,m4]
  · intro t ht
    have e:(∫x,phase F t (X x) ∂μ)=(∫x,phase F t x ∂μ):=integral_congr_ae (eq.mono (fun x hx=>congrArg (phase F t) hx))
    rw [e];exact g t ht

end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.native_bounded_parent
