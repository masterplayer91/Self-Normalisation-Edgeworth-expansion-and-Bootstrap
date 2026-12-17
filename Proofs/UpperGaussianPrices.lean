import UpperResponseSummary
import ParentScorePrice
import CubicLevelControl
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification OrdinaryCLT EmpiricalPrice EmpiricalGaussian GrowingGaussian

/-- Taylor remainder when only covariance and the tensor change at a fixed
trial radius. All norms are entrywise supremum norms as in the fitted chart. -/
theorem unshifted_chart_bounds {p:ℕ}(A W:Entries p)(m t:Tensor3 p){J K β:ℝ}
    (jp:0<J)(kp:0<K)(bn:0≤β)(bs:β≤1)
    (aa:‖A‖^2≤J*β)(ta:‖t‖^2≤K*β)(dw:‖A-W‖≤J*β)(dm:‖m-t‖≤J*β):
    let d:SignedState p:=((A,0),m);let d₀:SignedState p:=((W,0),t)
    ‖d‖^2≤(J+2*K+2*J^2)*β ∧ ‖d-d₀‖≤J*β:=by
  intro d d₀
  have ff:‖m‖≤‖m-t‖+‖t‖:=by simpa only [sub_add_cancel] using norm_add_le (m-t) t
  have sq:=pow_le_pow_left₀ (norm_nonneg _) ff 2
  have sd:=pow_le_pow_left₀ (norm_nonneg _) dm 2
  have bq:β^2≤β:=by nlinarith only [mul_le_mul_of_nonneg_left bs bn]
  have d2:‖m‖^2≤(2*K+2*J^2)*β:=by
    nlinarith only [sq,sd,sq_nonneg (‖m-t‖-‖t‖),ta,mul_le_mul_of_nonneg_left bq (sq_nonneg J)]
  have fj:0≤J*β:=mul_nonneg jp.le bn
  constructor
  · dsimp only [d];simp only [Prod.norm_def,norm_zero,max_eq_left (norm_nonneg _)]
    rcases le_total ‖A‖ ‖m‖ with hb|hb
    · rw [max_eq_right hb];nlinarith only [d2,fj]
    · rw [max_eq_left hb];nlinarith only [aa,mul_nonneg kp.le bn,mul_nonneg (sq_nonneg J) bn]
  · change max (max ‖A-W‖ ‖(0:Vec p)-0‖) ‖m-t‖≤_;simpa only [sub_self,norm_zero,max_le_iff] using And.intro (And.intro dw fj) dm

open OperatorCylinder
theorem raw_signed_gaussian_price_uniform(p:ℕ){K M T κ Λ η:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(kp₂:0<K)(tp:0≤T){U:ℝ}:
    ∃δ J:ℝ,0<δ ∧ 0<J ∧ ∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)
    (mx:Measurable X)(mr:Measurable r){h β:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(be:h^2*(∫w,r w^4 ∂μ)≤β)(small:β≤δ)(mean:∀j,∫w,X w j ∂μ=0)
    (A D:Matrix (Fin (p+1)) (Fin (p+1)) ℝ)(cov:secondRow μ X=gram A)(unit:∀i,gram A i i=1)
    (sa:spectrum (gram A) κ Λ)(sd:spectrum (gram D) κ Λ)(a:ℝ)(ac:a∈Icc η (1-η)),
    let R:Entries (p+1):=gram A;let z:=upperScatterRadius (R,a);let y:Vec (p+1):=fun _=>z
    let B:=rawScore X y h;let m:=thirdRow μ X
    ‖(R,z)‖≤M→|z|≤T→secondRow μ B=gram D→
    |signedCorner D y (h • thirdRow μ B)-a-rawCubic ((R,a),h • m)|≤J*β:=by
  obtain ⟨L,jp,cmp⟩:=raw_response_summary_uniform (p:=p+1) (U:=U) tp kp₂
  obtain ⟨d,C,dp,cp,pr⟩:=uniform_signed_transport (B:=M) p kp Lp
  let F:=L+2*K+2*L^2
  have fp:0<F:=by dsimp only [F];positivity
  let δ:=min 1 (d^2/F)
  have d0:0<δ:=lt_min one_pos (div_pos (sq_pos_of_pos dp) fp)
  refine ⟨δ,1+C*(F+L),d0,by positivity,?_⟩
  intro Ω _ μ _ X r mx mr h β hp rx cap e2 be small mean A D cov unit sa sd a ac R z y B m capR zt gB
  let s:=∫w,r w^3 ∂μ;let b:=h^2*(∫w,r w^4 ∂μ)
  obtain ⟨_,sp,b0,cs,x3⟩:=radial_prices μ X r mx mr hp kp₂ rx cap e2
  have bn:0≤β:=b0.trans be
  have bs:β≤1:=small.trans (min_le_left ..)
  have dg(i): (∫w,(X w i)^2 ∂μ)=1:=by simpa only [pow_two] using ((congrFun (congrFun cov i) i).trans (unit i))
  obtain ⟨cr,qs,_,dm0⟩:=cmp μ X r mx mr hp rx cap e2 mean dg y (fun _=>zt) (be.trans bs)
  let Q:Entries (p+1):=gram D;let Z:Entries (p+1):=h • (-rawCovPrice μ X y)
  let m₀:=h • m;let mY:=h • thirdRow μ B
  have qeq:upperDelta μ X B=Q-R:=by simp only [upperDelta,gB,cov,Q,R]
  have qsize:‖Q-R‖^2≤L*β:=by rw [←qeq];exact qs.trans (mul_le_mul_of_nonneg_left be jp.le)
  have ms₀:‖m₀‖≤h*s:=by dsimp only [m₀];rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp];exact mul_le_mul_of_nonneg_left x3 hp.le
  have mbound:‖m₀‖^2≤K*β:=(pow_le_pow_left₀ (norm_nonneg _) ms₀ 2).trans (cs.trans (mul_le_mul_of_nonneg_left be kp₂.le))
  have lb:L*b≤L*β:=mul_le_mul_of_nonneg_left be jp.le
  have nn:0≤L*β:=mul_nonneg jp.le bn
  have fix:‖(Q-R)-Z‖≤L*β:=by
    rw [←qeq];apply (pi_norm_le_iff_of_nonneg nn).2;intro i;apply (pi_norm_le_iff_of_nonneg nn).2;intro j
    change |upperDelta μ X B i j-h*(-rawCovPrice μ X y i j)|≤_;rw [mul_neg,sub_neg_eq_add];exact (cr i j).trans lb
  have sk:‖mY-m₀‖≤L*β:=by
    dsimp only [m₀,mY,m];rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hp];exact dm0.trans lb
  obtain ⟨sq,rr⟩:=unshifted_chart_bounds (Q-R) Z mY m₀ jp kp₂ bn bs qsize mbound fix sk
  have lim:F*β≤d^2:=by have v:=small.trans (min_le_right 1 (d^2/F));linarith only [(le_div_iff₀ fp).mp v]
  let e:SignedState (p+1):=(((Q-R),0),mY)
  have ec:‖e‖≤d:=by nlinarith only [show ‖e‖^2≤d^2 from sq.trans lim,dp,(norm_nonneg e),sq_nonneg (‖e‖-d)]
  have sy(i j):Z i j=Z j i:=by dsimp [Z,rawCovPrice];ring
  have w:=pr A D z y 0 mY m₀ Z capR sa sd (by simpa only [show y-(fun _=>z)=0 by exact sub_self _] using ec) sy
  have deq:y-(fun _=>z)=0:=sub_self _
  simp only [deq] at w
  change |signedCorner D y mY-diagonalCdf A false z-firstPrice A z Z 0 m₀|≤_ at w
  have pp:=raw_rank_price μ X A R rfl unit kp Lp sa ep eu ac h
  have rank:diagonalCdf A false z=a:=(rank_reference_facts A R rfl unit kp Lp sa ep eu ac).1
  have sh:h*rawCubic ((R,a),m)=rawCubic ((R,a),h • m):=by
    simpa only [cubicValue] using (cubic_value_smul .raw (R,a) m h).symm
  change firstPrice A z Z 0 m₀=h*rawCubic ((R,a),m) at pp
  rw [pp,rank,sh] at w
  apply w.trans
  have ss:=mul_le_mul_of_nonneg_left (add_le_add sq rr) cp
  change C*(‖e‖^2+‖e-((Z,0),m₀)‖)≤_
  change C*(‖e‖^2+‖e-((Z,0),m₀)‖)≤C*(F*β+L*β) at ss
  nlinarith only [ss,bn]

theorem raw_signed_gaussian_price {Ω:Type*}[MeasurableSpace Ω](p:ℕ){K M T κ Λ η:ℝ}
    (kp:0<κ)(Lp:0<Λ)(ep:0<η)(eu:η≤1/2)(kp₂:0<K)(tp:0≤T){U:ℝ}:
    ∃δ J:ℝ,0<δ ∧ 0<J ∧ ∀(μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ)
    (mx:Measurable X)(mr:Measurable r){h β:ℝ}(hp:0<h)(rx:∀w,1≤r w ∧ ‖X w‖≤r w)(cap:∀w,h*r w≤U)
    (e2:(∫w,r w^2 ∂μ)≤K)(be:h^2*(∫w,r w^4 ∂μ)≤β)(small:β≤δ)(mean:∀j,∫w,X w j ∂μ=0)
    (A D:Matrix (Fin (p+1)) (Fin (p+1)) ℝ)(cov:secondRow μ X=gram A)(unit:∀i,gram A i i=1)
    (sa:spectrum (gram A) κ Λ)(sd:spectrum (gram D) κ Λ)(a:ℝ)(ac:a∈Icc η (1-η)),
    let R:Entries (p+1):=gram A;let z:=upperScatterRadius (R,a);let y:Vec (p+1):=fun _=>z
    let B:=rawScore X y h;let m:=thirdRow μ X
    ‖(R,z)‖≤M→|z|≤T→secondRow μ B=gram D→
    |signedCorner D y (h • thirdRow μ B)-a-rawCubic ((R,a),h • m)|≤J*β:=by
  obtain ⟨δ,J,dp,jp,run⟩:=raw_signed_gaussian_price_uniform p (U:=U) (M:=M) kp Lp ep eu kp₂ tp
  exact ⟨δ,J,dp,jp,fun μ _=>run μ⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.raw_signed_gaussian_price
