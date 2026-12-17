import CubicLevelControl
import OneSidedLevelJets
import OrdinaryStandardFitted
import FiniteEmpiricalQuantile
open MeasureTheory Real Set Metric Finset
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalGaussian OrdinaryCLT OperatorCylinder

/-- Invert the signed expansion at the true discontinuous empirical table. Constants
are uniform in the covariance and the scaled third tensor. The square of the
tensor norm and the signed CDF remainder are the only rate prices. -/
theorem actual_raw_cutoff (p:ℕ){κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2):
    ∃d C:ℝ,0<d ∧ 0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1))(unit:Vec (p+1))(up:∀j,0<unit j),
    ∀(S:Entries (p+1))(T:Tensor3 (p+1))(a v:ℝ),(S,a)∈spectralClass (p+1) κ K η 1→
    a∈Icc (2*η) (1-2*η)→0<v→v+‖T‖≤d→
    (∀b∈Icc η (1-η),
    |(Measure.pi (fun _:Fin n=>(standardizedFitted x unit:Measure (Vec (p+1))))).real
        {y|maximum .upper y≤upperScatterRadius (S,b)}-(b+rawCubic ((S,b),T))|≤v)→
    |cutoff empirical .upper x a-(upperScatterRadius (S,a)+quantCubic ((S,a),T))|≤C*(v+‖T‖^2):=by
  obtain ⟨r,M,rp,m0,jet⟩:=uniform_level_tangent p (B:=1) kp Kp ep eu
  obtain ⟨J,jp,cubic⟩:=cubic_level_control kp Kp ep eu .raw (p:=p)
  let A:ℝ:=max 1 J
  have a1:1≤A:=le_max_left ..
  have ja:J≤A:=le_max_right ..
  have ap:0<A:=by linarith only [a1]
  let ρ:=min (min (min r η) (1/4)) 1
  have rh:0<ρ:=lt_min (lt_min (lt_min rp ep) (by norm_num)) zero_lt_one
  have rr:ρ≤r:=((min_le_left ..).trans (min_le_left ..)).trans (min_le_left ..)
  have re:ρ≤η:=((min_le_left ..).trans (min_le_left ..)).trans (min_le_right ..)
  have rq:ρ≤1/4:=(min_le_left ..).trans (min_le_right ..)
  let d:=ρ/(8*A)
  refine ⟨d,12*(1+M)*(1+A^2),by dsimp [d];positivity,by positivity,?_⟩
  intro n _ x unit up S T a v mem mid vp small signed
  let u:=J*‖T‖;let e:=v+u^2;let D:=2*e+e
  have un:0≤u:=mul_nonneg jp.le (norm_nonneg _)
  have en:0<e:=by dsimp [e];positivity
  have dp:0<D:=by dsimp [D];positivity
  have price:A*(v+‖T‖)≤ρ/8:=by
    change v+‖T‖≤ρ/(8*A) at small
    have b:=(le_div_iff₀ (by positivity:0<8*A)).mp small
    linarith only [show 8*(A*(v+‖T‖))=(v+‖T‖)*(8*A) by ring,b]
  have v1:v≤A*v:=by simpa using mul_le_mul_of_nonneg_right a1 vp.le
  have u1:u≤A*‖T‖:=mul_le_mul_of_nonneg_right ja (norm_nonneg _)
  have uv:u+v≤ρ/8:=by linarith only [u1,v1,price,mul_add A v ‖T‖]
  have uq:u≤1/4:=by linarith only [uv,vp,rq]
  have usq:u^2≤u:=by nlinarith only [mul_nonneg un (show 0≤1-u by linarith only [uq])]
  have ud:u+D≤ρ:=by dsimp [D,e];linarith only [usq,uv,un,vp,rh]
  have unitD:D≤1:=by linarith only [ud,un,rq]
  let I:=Icc η (1-η)
  let F:=fun y:ℝ=>empirical x {w|maximum .upper w≤y}
  let q:=fun b:ℝ=>upperScatterRadius (S,b)
  let c:=fun b:ℝ=>rawCubic ((S,b),T)
  have bound(b:ℝ)(bc:b∈I):|c a|≤u ∧ |c b-c a|≤u*|b-a|:=cubic S T a b mem bc
  have ac:a∈I:=mem.2.1
  have ca:= (bound a ac).1
  have mono:Monotone F:=by intro s t st;exact EmpiricalCalibration.freq_mono (fun _ h=>h.trans st)
  have err(b:ℝ)(bc:b∈I):|F (q b)-(b+c b)|≤v:=by
    dsimp [F,q,c];rw [standardizedFitted_cdf x unit up];exact signed b bc
  have offsets(t:ℝ)(tb:t∈({(-1:ℝ),1}:Set ℝ)):|-(c a)+t*D|≤u+D:=by
    apply (abs_add_le ..).trans
    simp only [abs_neg,abs_mul];have ta:|t|=1:=by rcases tb with t|t <;>simp_all
    rw [ta,one_mul,abs_of_pos dp];linarith only [ca]
  have inside(t:ℝ)(tb:t∈({(-1:ℝ),1}:Set ℝ)):a-c a+t*D∈I:=by
    have ab:=abs_le.mp (offsets t tb)
    exact ⟨by linarith only [ab.1,ud,re,mid.1],by linarith only [ab.2,ud,re,mid.2]⟩
  have bracket:=Rank.perturbed_quantile_bracket I F q c mono ac un uq vp.le en ca
    (fun b bc=>(bound b bc).2) err inside
  let den:=fittedDensity (S,a)
  have jt:=jet S a mem
  have side(t:ℝ)(tb:t∈({(-1:ℝ),1}:Set ℝ)):
      |q (a-c a+t*D)-(q a-c a/den)|≤11*M*e:=by
    let w:= -(c a)+t*D
    have wabs:|w|≤u+D:=offsets t tb
    have sq:w^2≤2*u^2+2*D^2:=by
      have b:=sq_le_sq₀ (abs_nonneg w) (add_nonneg un dp.le) |>.mpr wabs
      rw [sq_abs] at b;nlinarith only [b,sq_nonneg (u-D)]
    have dsq:D^2≤D:=by nlinarith only [mul_nonneg dp.le (sub_nonneg.mpr unitD)]
    have tw:=jt.2 w (wabs.trans (ud.trans rr))
    have id:q (a-c a+t*D)-(q a-c a/den)=
      (upperScatterRadius (S,a+w)-upperScatterRadius (S,a)-w/den)+(t*D)*den⁻¹:=by
      rw [show a-c a+t*D=a+w by dsimp [w];ring];dsimp only [q,w];ring
    rw [id];apply (abs_add_le ..).trans
    have b2:|(t*D)*den⁻¹|≤D*M:=by
      rw [abs_mul,abs_mul,abs_of_pos dp]
      have ta:|t|=1:=by rcases tb with t|t <;>simp_all
      rw [ta,one_mul];exact mul_le_mul_of_nonneg_left jt.1 dp.le
    apply (add_le_add tw b2).trans
    have sm1:=mul_le_mul_of_nonneg_left sq m0
    have sm2:=mul_le_mul_of_nonneg_left dsq m0
    have sm3:=mul_nonneg m0 vp.le
    dsimp [D,e] at *
    nlinarith only [sm1,sm2,sm3]
  have l:=abs_le.mp (side (-1) (by simp));have r':=abs_le.mp (side 1 (by simp))
  have br:q (a-c a-D)≤cutoff empirical .upper x a ∧ cutoff empirical .upper x a≤q (a-c a+D):=bracket
  simp only [neg_one_mul,one_mul,←sub_eq_add_neg] at l r'
  have midbd:|cutoff empirical .upper x a-(q a-c a/den)|≤11*M*e:=by
    rw [abs_le];exact ⟨by linarith only [l.1,br.1],by linarith only [r'.2,br.2]⟩
  have su:u^2≤A^2*‖T‖^2:=by simpa only [mul_pow] using (sq_le_sq₀ un (mul_nonneg ap.le (norm_nonneg _))).mpr u1
  have ev:e≤(1+A^2)*(v+‖T‖^2):=by dsimp [e];nlinarith only [su,mul_nonneg (sq_nonneg A) vp.le,sq_nonneg ‖T‖]
  change |cutoff empirical .upper x a-(q a+(-(c a)/den))|≤_
  rw [neg_div,←sub_eq_add_neg];apply midbd.trans
  exact (mul_le_mul_of_nonneg_left ev (by positivity)).trans (by nlinarith only [mul_nonneg (mul_nonneg (show 0≤1+A^2 by positivity) (show 0≤v+‖T‖^2 by positivity)) (show 0≤12+M by positivity)])
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.actual_raw_cutoff
