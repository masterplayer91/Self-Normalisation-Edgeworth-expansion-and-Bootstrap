import FittedShiftBudget
import JointScoreBudget
import UpperResponseSummary
import PhysicalRankCenters
import JointRankFaces
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification OrdinaryCLT EmpiricalReservoir EmpiricalGaussian GrowingGaussian OperatorCylinder

theorem fitted_gaussian_price_uniform(p:ℕ)(flag:Bool){K U κ Λ η Z W F:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(k0:0<K)(wp:0≤W)(fp:0≤F):
    ∃δ J:ℝ,0<δ ∧ 0<J ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)
    (mx:Measurable X)(mr:Measurable r){h β:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(be:h^2*(∫w,r w^4 ∂μ)≤β)(small:β≤δ)(mean:∀j,∫w,X w j ∂μ=0)
    (A D:M (p+1))(cov:secondRow μ X=gram A)(unit:∀i,gram A i i=1)
    (sa:spectrum (gram A) κ Λ)(sd:spectrum (gram D) κ Λ)(a:ℝ)(ac:a∈Icc η (1-η)),
    let R:Entries (p+1):=gram A;let z:=upperScatterRadius (R,a);let m:=thirdRow μ X
    let T:=cubePart (meanFaceCell μ X h);let q:Whole (p+1):=(((R,a),T),(0,h))
    let B:=correctedScore μ X h q flag;let Q:=baseScore μ X h R a
    let y:=fun j =>correctedFace flag j q;let c:=chosenShift flag ((R,a),m);let v₀:Vec (p+1):=fun _=>h*c
    ‖(R,z)‖≤Z → q∈faceCenters (p+1) κ Λ η 1 (1+K) 1 → ‖T‖≤h*(∫w,r w^3 ∂μ) →
    |c|≤W*‖m‖ → ‖y-(fun _=>z)-v₀‖≤F*β → secondRow μ B=gram D→
    |signedCorner D y (h • thirdRow μ B)-a-(if flag then 0 else h*biasCubic ((R,a),m))|≤J*β:=by
  obtain ⟨J,jp,cmp⟩:=fitted_response_summary_uniform p flag (A:=1) (W:=1+K) (H:=1) (U:=U) kp Lp ep eu k0
  obtain ⟨d,C,dp,cp,pr⟩:=uniform_signed_transport (B:=Z) p kp Lp
  let V:=1+J+F+2*(W^2*K+F^2+K+J^2)
  have vp:0<V:=by dsimp [V];positivity
  let δ:=min 1 (d^2/V)
  refine ⟨δ,1+C*(2*V),lt_min zero_lt_one (div_pos (sq_pos_of_pos dp) vp),by positivity,?_⟩
  intro Ω _ μ _ X r mx mr h β hp rx cap e2 be small mean A D cov unit sa sd a ac R z m T q B Q y c v₀ capR qc tc cb loc gB
  let s:=∫w,r w^3 ∂μ;let b:=h^2*(∫w,r w^4 ∂μ)
  obtain ⟨ir,sp,b0,cs,x3⟩:=radial_prices μ X r mx mr hp k0 rx cap e2
  have bn:0≤β:=b0.trans be
  have bs:β≤1:=small.trans (min_le_left ..)
  obtain ⟨_,cr,qs,_,dm0⟩:=cmp μ X r mx mr hp rx cap e2 mean tc qc (be.trans bs)
  let H:Entries (p+1):=h • (-covFirst μ X Q)
  let m₀:=h • m;let mY:=h • thirdRow μ B
  let S:Entries (p+1):=gram D
  have qeq:upperDelta μ X B=S-R:=by simp only [upperDelta,gB,cov,S,R]
  have qsize:‖S-R‖^2≤J*β:=by rw [←qeq];exact qs.trans (mul_le_mul_of_nonneg_left be jp.le)
  have ms₀:‖m₀‖≤h*s:=by dsimp only [m₀];rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp];exact mul_le_mul_of_nonneg_left x3 hp.le
  have mbound:‖m₀‖^2≤K*β:=(pow_le_pow_left₀ (norm_nonneg _) ms₀ 2).trans (cs.trans (mul_le_mul_of_nonneg_left be k0.le))
  have lb:J*b≤J*β:=mul_le_mul_of_nonneg_left be jp.le
  have nn:0≤J*β:=mul_nonneg jp.le bn
  have fix:‖(S-R)-H‖≤J*β:=by
    rw [←qeq];apply (pi_norm_le_iff_of_nonneg nn).2;intro i;apply (pi_norm_le_iff_of_nonneg nn).2;intro j
    change |upperDelta μ X B i j-h*(-covFirst μ X Q i j)|≤_;rw [mul_neg,sub_neg_eq_add];exact (cr i j).trans lb
  have sk:‖mY-m₀‖≤J*β:=by
    dsimp only [m₀,mY,m];rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp];exact dm0.trans lb
  have vc:‖v₀‖≤W*‖m₀‖:=by
    simp only [v₀,m₀,pi_norm_const,Real.norm_eq_abs,abs_mul,abs_of_pos hp,norm_smul]
    nlinarith only [mul_le_mul_of_nonneg_left cb hp.le]
  have vs:‖v₀‖^2≤W^2*K*β:=by
    have u:=pow_le_pow_left₀ (norm_nonneg _) vc 2
    rw [mul_pow] at u
    nlinarith only [u,mul_le_mul_of_nonneg_left mbound (sq_nonneg W)]
  obtain ⟨sz,dev⟩:=small_signed_state (S-R) H (y-fun _=>z) v₀ mY m₀ bn bs jp.le k0.le wp fp qsize fix vs loc mbound sk
  let e:SignedState (p+1):=(((S-R),y-fun _=>z),mY)
  have lim:V*β≤d^2:=by have v:=small.trans (min_le_right 1 (d^2/V));linarith only [(le_div_iff₀ vp).mp v]
  have ec:‖e‖≤d:=by nlinarith only [show ‖e‖^2≤d^2 from sz.trans lim,dp,(norm_nonneg e),sq_nonneg (‖e‖-d)]
  have sy(i j):H i j=H j i:=by
    change h*(-(∫z,X z i*Q z j+Q z i*X z j ∂μ))=h*(-(∫z,X z j*Q z i+Q z j*X z i ∂μ))
    congr 2;apply integral_congr_ae;filter_upwards with x;ring
  have w:=pr A D z y v₀ mY m₀ H capR sa sd ec sy
  change |signedCorner D y mY-diagonalCdf A false z-firstPrice A z H v₀ m₀|≤_ at w
  have ix(i):Integrable (fun z=>X z i) μ:=(ir 1).mono' (((measurable_pi_apply i).comp mx).aestronglyMeasurable)
    (ae_of_all _ fun x=>by simpa using (norm_le_pi_norm (X x) i).trans (rx x).2)
  have im(i j k):Integrable (fun z=>X z i*X z j*X z k) μ:=by
    apply (ir 3).mono' (show Measurable (fun z=>X z i*X z j*X z k) from by fun_prop).aestronglyMeasurable
    filter_upwards with x
    rw [norm_mul,norm_mul]
    have nb:0≤r x:=zero_le_one.trans (rx x).1
    have u(l):‖X x l‖≤r x:=(norm_le_pi_norm (X x) l).trans (rx x).2
    exact (mul_le_mul (mul_le_mul (u i) (u j) (norm_nonneg _) nb) (u k) (norm_nonneg _) (mul_nonneg nb nb)).trans_eq (by ring)
  have pp:=calibrated_rank_price μ X A R rfl cov (sym_gram A) unit kp Lp sa ep eu ac ix mean im h flag
  have rank:diagonalCdf A false z=a:=(rank_reference_facts A R rfl unit kp Lp sa ep eu ac).1
  change firstPrice A z H v₀ m₀=_ at pp
  rw [pp,rank] at w
  apply w.trans
  change C*(‖e‖^2+‖e-((H,v₀),m₀)‖)≤_
  have ss:=mul_le_mul_of_nonneg_left (add_le_add sz dev) cp
  change C*(‖e‖^2+‖e-((H,v₀),m₀)‖)≤C*(V*β+V*β) at ss
  nlinarith only [ss,bn]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_gaussian_price_uniform
