import NativeActualUpper
import RelativeRowInput
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveRestore
open Experiments Specification ScalarMarked EndpointVariance FaceDeletion AdaptiveMarks PhysicalTail ScalarTangent

theorem raw_clipped_array {q M b ρ₀ ρ:ℝ} (q3:3≤q)(q4:q≤4)(m0:0≤M)(bc:0<b)
    (rn:0≤ρ₀)(rg:ρ₀<ρ)(r1:ρ<1):
    ∃K B:ℝ,0<K ∧ 0<B ∧ ∀ᶠ τ:ℝ in atTop,∀{p n:ℕ}(P:RowLaw p)(j:Fin p)(r x h:ℝ)(weak:Bool),
    2≤n → (n:ℝ)*r^2=1 → 0<r → 0≤x → max 1 x≤h → r*h*τ=1 → momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
    let μ:=array (P:Measure (Vec p)) n
    let X:=fun y:Fin n→Vec p=>Deletion.root (fun i=>y i j)
    let Y:=fun y:Fin n→Vec p=>Deletion.root (fun i=>truncate τ (y i j))
    (n:ℝ)*K*τ^(-q)≤1 → (n:ℝ)*K* |γ|/τ^3≤1 →
    μ.real ((X ⁻¹' scalarUpper weak x) ∆ (Y ⁻¹' scalarUpper weak x))≤B*Deletion.gaussianTail x*((n:ℝ)*τ^(-q)):=by
  obtain ⟨K,B,kp,bp,ev⟩:=raw_clipped_from_upper q3 q4 m0 bc rn rg r1 (actual_affine_upper q3 q4 m0 bc rn rg r1)
  refine ⟨K,B,kp,bp,?_⟩
  filter_upwards [ev] with τ ready
  intro p n P j r x h weak n2 sc rp xn hh size mom std gap γ μ X Y fsm usm
  let marginal:=(P:Measure (Vec p)).map (fun z=>z j)
  let D:={y|exceed weak x y}
  let Z:=decision (m:=n) D id ∆ decision D (truncate τ)
  have mD:MeasurableSet D:=by cases weak;exact measurableSet_lt measurable_const measurable_id;exact measurableSet_le measurable_const measurable_id
  have mt:Measurable (truncate τ):=measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const
  have er:MeasurableSet Z:=(mD.preimage Deletion.measurable_root).symmDiff (mD.preimage (Deletion.measurable_root.comp (measurable_pi_lambda _ fun i=>mt.comp (measurable_pi_apply i))))
  let y:=fun v:Fin n→Vec p=>fun i=>v i j
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have tr:MeasurePreserving y μ (Deletion.iid marginal n):=measurePreserving_pi (fun _:Fin n=>(P:Measure (Vec p))) _ (fun _=>(measurable_pi_apply j).measurePreserving _)
  have eql:scalarUpper weak x=D:=by cases weak <;> rfl
  rw [eql];change μ.real (y ⁻¹' Z)≤_
  rw [tr.measureReal_preimage er.nullMeasurableSet]
  exact ready P j r x h weak n2 sc rp xn hh size mom std gap fsm usm

/-- Signed native scalar expansion on the original sample, at strict or closed
thresholds. The hypotheses concern only the qth moment and the singleton
projected Cramér condition. -/
theorem raw_relative {q M b ρ₀ ρ:ℝ} (q3:3≤q)(q4:q≤4)(m0:0≤M)(bc:0<b)
    (rn:0≤ρ₀)(rg:ρ₀<ρ)(r1:ρ<1):
    IndependentExpansion.nativeRelativeInput q M b ρ₀:=by
  obtain ⟨Kc,Bc,kcp,bcp,cut⟩:=raw_clipped_array q3 q4 m0 bc rn rg r1
  obtain ⟨Kd,Bd,kdp,bdp,aff⟩:=relative_tangent q3 q4 m0 bc rn rg r1
  obtain ⟨η,Bt,ep,btp,tan⟩:=tangent_relative q3 q4 m0 bc rn rg r1
  let K:=1+Kc+Kd+4
  have kp:0<K:=by dsimp [K];positivity
  let α:=min η K⁻¹
  have ap:0<α:=lt_min ep (inv_pos.mpr kp)
  refine ⟨α,Bc+Bd+Bt,ap,by positivity,?_⟩
  filter_upwards [cut,aff,tan,eventually_gt_atTop (0:ℝ)] with τ cut' aff' tan' τp
  intro p n P j r x h weak n2 sc rp xn hh size mom std gap γ u F μ X Fs us
  let Y:=fun y:Fin n→Vec p=>Deletion.root (fun i=>truncate τ (y i j))
  let Z:=fun y:Fin n→Vec p=>∑i,tangentRow j r τ x (y i)
  let Q:=Deletion.gaussianTail x
  have Qn:0≤Q:=ENNReal.toReal_nonneg
  have F0:0≤F:=by dsimp only [F];positivity
  have h0:0≤h:=xn.trans ((le_max_right ..).trans hh)
  have u0:0≤u:=by dsimp only [u];positivity
  have ueq:u=(n:ℝ)* |γ|/τ^3:=by dsimp [u];rw [mul_assoc,third_budget τp sc size];ring
  have small {v:ℝ}(vp:0≤v)(vv:v≤α){C:ℝ}(c:C≤K):C*v≤1:=
    (mul_le_mul_of_nonneg_right c vp).trans ((mul_le_mul_of_nonneg_left (vv.trans (min_le_right ..)) kp.le).trans_eq (mul_inv_cancel₀ kp.ne'))
  have fs(C:ℝ)(c:C≤K):(n:ℝ)*C*τ^(-q)≤1:=by calc _=C*F:=by dsimp only [F];ring
                                                     _≤_:=small F0 Fs c
  have us'(C:ℝ)(c:C≤K):(n:ℝ)*C* |γ|/τ^3≤1:=by calc _=C*u:=by rw [ueq];ring
                                                        _≤_:=small u0 us c
  have k1:Kc≤K:=by dsimp [K];linarith
  have cu:=cut' P j r x h weak n2 sc rp xn hh size mom std gap (fs Kc k1) (us' Kc k1)
  have af:=aff' P j r x h weak n2 sc rp xn hh size mom std gap
    (by simpa only [mul_assoc] using fs Kd (by dsimp [K];linarith))
    (by have w:=us' 4 (by dsimp [K];linarith);convert w using 1 <;> ring)
  have ta:=tan' P j r x h weak (by omega) sc rp xn hh size mom std gap (Fs.trans (min_le_left ..)) (us.trans (min_le_left ..))
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  haveI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  let E:=scalarUpper weak x
  have eqE(y:ℝ):y∈E ↔ exceed weak x y:=by cases weak <;> rfl
  have f(y:Vec p):r*truncate τ (y j)-r^2*x/2*((truncate τ (y j))^2-1)=tangentRow j r τ x y:=by unfold tangentRow;ring
  have e1:(Y ⁻¹' E)= {z|exceed weak x (Deletion.root (fun i=>truncate τ (z i j)))}:=by ext z;exact eqE _
  have e2:(Z ⁻¹' E)={z|exceed weak x (rowsum (fun y:Vec p=>r*truncate τ (y j)-r^2*x/2*((truncate τ (y j))^2-1)) z)}:=by
    ext z;simp only [f];exact eqE _
  have cr:|μ.real (X ⁻¹' E)-μ.real (Y ⁻¹' E)|≤Bc*Q*F:=(FixedDimension.abs_mass_le_cross μ _ _).trans cu
  have cy:|μ.real (Y ⁻¹' E)-μ.real (Z ⁻¹' E)|≤Bd*Q*(F+u^2):=by
    apply (FixedDimension.abs_mass_le_cross μ _ _).trans;rw [e1,e2]
    have sq:((n:ℝ)*γ/τ^3)^2=u^2:=by rw [ueq];simp only [div_pow,mul_pow,sq_abs]
    rw [←sq];exact af
  rw [normal_tail]
  change |μ.real (X ⁻¹' E)-Q+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤(Bc+Bd+Bt)*Q*(F+u^2)
  change |μ.real (Z ⁻¹' E)-Q+γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤Bt*Q*(F+u^2) at ta
  obtain ⟨l₁,u₁⟩:=abs_le.mp cr;obtain ⟨l₂,u₂⟩:=abs_le.mp cy;obtain ⟨l₃,u₃⟩:=abs_le.mp ta
  have rem:0≤Bc*Q*u^2:=by positivity
  apply abs_le.mpr;constructor <;> nlinarith only [l₁,u₁,l₂,u₂,l₃,u₃,rem]

end SelfNormalized.AdaptiveRestore
#print axioms SelfNormalized.AdaptiveRestore.raw_relative
