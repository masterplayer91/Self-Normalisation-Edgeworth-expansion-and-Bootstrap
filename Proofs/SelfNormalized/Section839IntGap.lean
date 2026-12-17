import SelfNormalized.Section838StripNorm
import SelfNormalized.Section838FouPhase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base EvenFit.Motion EvenFit.Moving
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

-- Same projected Cramér assumption as in Specification. Singleton
-- projections suffice here, uniformly in the tangent coefficient.
def projectedGap {p} (P : ProbabilityMeasure (Vec p)) (m : ℕ) (b ρ : ℝ) : Prop :=
  ∀ (J : Finset (Fin p)), J.Nonempty → J.card ≤ m →
  ∀ u v : Vec p, b^2 ≤ ∑ j ∈ J, ((u j)^2+(v j)^2) →
  ‖∫ x, Complex.exp (Complex.I * ((∑ j ∈ J, (u j*x j + v j*((x j)^2-1))) : ℝ))
     ∂(P : Measure (Vec p))‖ ≤ ρ

open scoped ComplexConjugate
/-- Uniform gap for a measurable phase after any bounded row tilt. -/
theorem phase_tilt {Ω:Type*} [MeasurableSpace Ω] (P:ProbabilityMeasure Ω)
    {L ρ:ℝ} (r0:0≤ρ) (g:Ω→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L)
    (f:Ω→ℝ) (fm:Measurable f)
    (gap:‖SelfNormalized.Cramer.phi (P:Measure Ω) f‖≤ρ):
    ‖SelfNormalized.Cramer.phi (rowTilt P g gm cap:Measure Ω) f‖ ≤
      1-exp (-2*L)*(1-ρ)/2:=by
  let Q:=rowTilt P g gm cap
  let Y:=fun x=>Complex.exp ((f x:ℂ)*Complex.I)
  let z:=∫x,Y x ∂(Q:Measure Ω)
  have yn(x):‖Y x‖=1:=Complex.norm_exp_ofReal_mul_I _
  have yi(T:ProbabilityMeasure Ω):Integrable Y (T:Measure Ω):=by
    apply (integrable_const (1:ℝ)).mono' (show Measurable Y by unfold Y;fun_prop).aestronglyMeasurable
    exact ae_of_all _ (fun x=>(yn x).le)
  have zn:‖z‖≤1:=by
    apply (norm_integral_le_integral_norm Y).trans
    simp [yn]
  let F:=fun x=>1-(Y x*conj z).re
  have fn(x):0≤F x:=by
    apply sub_nonneg.mpr
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,yn,one_mul, RCLike.norm_conj];exact zn
  have fi(T:ProbabilityMeasure Ω):Integrable F (T:Measure Ω):=
    (integrable_const _).sub ((yi T).mul_const (conj z)).re
  have val(T:ProbabilityMeasure Ω):
      (∫x,F x ∂(T:Measure Ω))=1-((∫x,Y x ∂(T:Measure Ω))*conj z).re:=by
    have i:Integrable (fun x=>Y x*conj z) (T:Measure Ω):=(yi T).mul_const _
    dsimp only [F]
    have ir:Integrable (fun x=>(Y x*conj z).re) (T:Measure Ω):=i.re
    rw [integral_sub (integrable_const (1:ℝ)) ir,integral_const]
    have r:(∫x,(Y x*conj z).re ∂(T:Measure Ω))=(∫x,Y x*conj z ∂(T:Measure Ω)).re:=integral_re i
    rw [r,integral_mul_const];simp
  have lower:1-ρ≤∫x,F x ∂(P:Measure Ω):=by
    rw [val];apply sub_le_sub_left
    apply (Complex.re_le_norm _).trans
    rw [norm_mul,RCLike.norm_conj]
    exact (mul_le_mul gap zn (norm_nonneg _) r0).trans_eq (mul_one _)
  have qval:(∫x,F x ∂(Q:Measure Ω))=1-‖z‖^2:=by
    rw [val];change 1-(z*conj z).re=_
    rw [Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  have rev(x):|(-g) x|≤L:=by simpa using cap x
  have back:=tilted_expectation_bound Q gm.neg rev (fi Q) fn
  have gi:=int_bdd (P:Measure Ω) gm.exp (V:=exp L) (fun x=>by
    rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))
  have id:(rowTilt Q (-g) gm.neg rev:Measure Ω)=(P:Measure Ω):=tilted_neg_same gi
  change (∫x,F x ∂(rowTilt Q (-g) gm.neg rev:Measure Ω))≤exp (2*L)*(∫x,F x ∂(Q:Measure Ω)) at back
  rw [id,qval] at back
  have h:=mul_le_mul_of_nonneg_left (lower.trans back) (exp_nonneg (-2*L))
  rw [←mul_assoc,←exp_add,show -2*L+2*L=0 by ring,exp_zero,one_mul] at h
  change ‖z‖≤_
  nlinarith only [h,sq_nonneg (1-‖z‖)]


theorem original_gap (gap:projectedGap P 1 u ρ) (up:0<u)
    (j:Fin p) (b t:ℝ) (ht:u≤|t|):
    ‖SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*tangentValue b (y j))‖≤ρ:=by
  have s:=pow_le_pow_left₀ up.le ht 2
  rw [sq_abs] at s
  have h:=gap {j} (Finset.singleton_nonempty _) (by simp) (fun _=>t) (fun _=> -t*b)
    (by simp only [Finset.sum_singleton];exact s.trans (le_add_of_nonneg_right (sq_nonneg _)))
  unfold SelfNormalized.Cramer.phi
  apply le_trans _ h
  apply le_of_eq;congr 1
  apply integral_congr_ae;filter_upwards with x
  simp only [Finset.sum_singleton,tangentValue];congr 1;push_cast;ring


variable {α:Type*} [MeasurableSpace α]
theorem score_abs {Q:ProbabilityMeasure α} {h:α→ℝ} (sc:Score Q h L) :
    (∫y,|h y| ∂(Q:Measure α)) ≤ 1+L:=by
  have e:=integral_mono sc.int.abs ((integrable_const 1).add sc.second.int)
    (show (fun y=>|h y|) ≤ (fun _=>1)+(fun y=>h y^2) from fun y=>by
      simp only [Pi.add_apply];nlinarith [sq_abs (h y),sq_nonneg (|h y|-1/2)])
  erw [integral_add (integrable_const 1) sc.second.int] at e
  simpa using e.trans (add_le_add le_rfl sc.second.est)

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
