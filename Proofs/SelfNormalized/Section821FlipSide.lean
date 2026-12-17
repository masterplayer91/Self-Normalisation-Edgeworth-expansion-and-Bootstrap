import SelfNormalized.Section821FlipCentral
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

theorem flip_side (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s a:ℝ},curve F s∈Icc η (1-η) →
    ∀H:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    (sample P (k+l)).real {x|∃j,changed (k+l) (marks (k+l) H P a) s j x} ≤
      C*rate (k+l) p^2:=by
  let Y:=M*G
  have yn:0≤Y:=by unfold Y;positivity
  let S:=gaussianSaddleCap (η/2)
  have sn:0≤S:=sqrt_nonneg _
  let K:=varC M S S*G
  have kn:0≤K:=by unfold K varC;positivity
  let T:=(1+S)*K+weight Y γ u
  have wn:0≤weight Y γ u:=by linarith only [weight_ge (u:=u) yn r1]
  have tn:0≤T:=by unfold T;positivity
  obtain ⟨C,cp,q⟩:=flip_central yn up r0 r1 mn kp (by positivity:0<η/2) (by linarith:η/2<1) zero_lt_one
  refine ⟨C*(7+6*T),by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ F data gap fac s a tc H mass
  let d:ℝ:=0
  have dn:0≤d:=le_rfl
  let v:=fun _:Rows k p=>d
  let w:=fun _:Rows l p=>d
  have cz {i:ℕ} (μ:Measure (Rows i p)):Charge μ (fun _=>d) d:=
    ⟨measurable_const,fun _=>le_rfl,by simp [d],by simp [d]⟩
  have cv:Costs (k+l) P s v d:=⟨cz _,fun _=>cz _⟩
  have cw:Costs (k+l) P s w d:=⟨cz _,fun _=>cz _⟩
  let n:=k+l
  haveI:NeZero n:=inferInstanceAs (NeZero (k+l))
  let f:=marks n H P a
  have sc:Score P f Y:=marks_score data mn gn mass
  have cv':=Costs.pad_bound (u:=u) (f:=f) cv yn r1 (marks_half bk (by omega) data fac ep eu tc mn mass)
  have cw':=Costs.pad_bound (u:=u) (f:=f) cw yn r1 (marks_half bl (by omega) data fac ep eu tc mn mass)
  have g1:=safe (n:=n) (s:=s) (u:=u) (f:=f) yn r1 cv.1.nn
  have g2:=safe (n:=n) (s:=s) (u:=u) (f:=f) yn r1 cw.1.nn
  have cen:=Move.central_abs F ep tc
  have ss:|s|≤S*√(logSize 1 p):=gaussian_central_absolute P F data fac
    (by positivity:0<η/2) (by linarith:η/2<1) cen
  have oh:=overhead_bound (n:=n) (u:=u) sn kn yn r1 ss
  have hp:=root_pos p
  have mp:0≤mesh n p Y γ u:=by unfold mesh;positivity
  have zn:0≤overhead n p s Y γ u K:=by unfold overhead;positivity
  have bn:0≤1/rootDim p*d+overhead n p s Y γ u K:=by positivity
  have b:=q bk bl P F data f sc gap fac cen.1 cen.2 (add_nonneg bn bn)
    _ _ cv'.1.meas cw'.1.meas cv'.1.nn cw'.1.nn g1 g2 cv'.1.int cw'.1.int
    (add_le_add cv'.1.est cw'.1.est) (fun _ j=>⟨(cv'.2 j).int,(cw'.2 j).int,
      add_le_add (cv'.2 j).est (cw'.2 j).est⟩)
  have e:=b.trans (cost_total cp.le dn tn zn oh)
  rw [show d=0 from rfl,zero_add] at e
  exact e

end OrdinaryWildThreeHalves.EvenFit.Moving
