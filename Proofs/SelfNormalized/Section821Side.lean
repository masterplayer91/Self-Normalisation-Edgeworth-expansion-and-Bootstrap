import SelfNormalized.Section821Tame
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

theorem side (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s d a:ℝ},curve F s∈Icc η (1-η) → 0≤d →
    ∀H:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    ∀(v:Rows k p→ℝ) (w:Rows l p→ℝ), Costs (k+l) P s v d → Costs (k+l) P s w d →
    (sample P (k+l)).real {x|rootDim p* |OrdinaryWildThreeHalves.score x+
      a*contraction H (gramDiff P x)-s|≤v (halves k l x).1+w (halves k l x).2} ≤
      C*(d+rate (k+l) p^2):=by
  let Y:=M*G
  have yn:0≤Y:=by unfold Y;positivity
  let S:=gaussianSaddleCap (η/2)
  have sn:0≤S:=sqrt_nonneg _
  let K:=varC M S S*G
  have kn:0≤K:=by unfold K varC;positivity
  let T:=(1+S)*K+weight Y γ u
  have wn:0≤weight Y γ u:=by linarith only [weight_ge (u:=u) yn r1]
  have tn:0≤T:=by unfold T;positivity
  obtain ⟨C,cp,q⟩:=central yn up r0 r1 mn kp (by positivity:0<η/2) (by linarith:η/2<1) zero_lt_one
  refine ⟨C*(7+6*T),by positivity,?_⟩
  intro k l p _ _ _ _ bk bl P κ F data gap fac s d a tc dn H mass v w cv cw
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
  refine (measureReal_mono ?_).trans (b.trans (cost_total cp.le dn tn zn oh))
  intro x hx
  change rootDim p* |_|≤_ at hx
  let y:=(halves k l x).1
  let z:=(halves k l x).2
  change |OrdinaryWildThreeHalves.score x+shift n f x-s|≤pad n Y γ u s f v y+pad n Y γ u s f w z
  unfold f
  rw [shift_full]
  refine le_trans (b:=1/rootDim p*(v y+w z)) ?_ ?_
  · rw [one_div,inv_mul_eq_div,le_div_iff₀ hp,mul_comm];exact hx
  rw [mul_add]
  have aux (i:ℕ) (W:Rows i p→ℝ) (x:Rows i p):1/rootDim p*W x≤pad n Y γ u s f W x:=
    (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right mp)
  exact add_le_add (aux _ _ _) (aux _ _ _)

end OrdinaryWildThreeHalves.EvenFit.Moving
