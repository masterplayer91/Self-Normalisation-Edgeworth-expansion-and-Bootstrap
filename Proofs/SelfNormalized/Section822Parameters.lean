import SelfNormalized.Section822OrthoDefs
import SelfNormalized.Section822Cap
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}

/-- Sufficient scalar checks for every tilt in the inversion, independent
of the data and of the choice of the projected coordinates. -/
structure Limits (n p k:ℕ) (s Y κ K H T B c L M ρ:ℝ) : Prop where
  hn:0≤H
  tn:0≤T
  bn:0≤B
  bh:1≤B*H^4
  bt:1≤B*T^2
  pos:1≤K
  cutoff:|s|≤K*√(logSize n p)
  energy:k*contourSize k κ Y≤(K*√(logSize n p))^2
  ceiling:K*√(logSize n p)*guardHeight n H T s (logSize n p)≤c
  mgf:tax n (K*√(logSize n p)) B c (Motion.price k L M)≤1/n
  tv:variation c (2*(K*√(logSize n p))/√n) B * Motion.price k L M ≤ (1-ρ)/8

theorem limits (q:Limits n p k s Y κ K H T B c L M ρ) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (θ:Vec k) (e:energy θ≤contourSize k κ Y) :
    Strip n J h θ s H T B c ∧ Room n p k θ s (K*√(logSize n p)) B c L M ρ := by
  have kn:=zero_le_one.trans q.pos
  have ht:=q.tn
  have hh:=q.hn
  have ht':0≤guardHeight n H T s (logSize n p):=by unfold guardHeight;positivity
  have sz:(∑j,|θ j|) ≤ K*√(logSize n p):=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    have a:(∑j,|θ j|)^2≤ k*energy θ:= by
      simpa only [card_univ,Fintype.card_fin,sq_abs,energy] using
        sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j=>|θ j|)
    exact a.trans ((mul_le_mul_of_nonneg_left e (Nat.cast_nonneg _)).trans q.energy)
  refine ⟨⟨q.hn,q.tn,q.bn,q.bh,q.bt,?_⟩,
    ⟨⟨?_,q.cutoff,le_mul_of_one_le_left (sqrt_nonneg _) q.pos⟩,q.mgf,q.tv⟩⟩
  · intro ε he x hx
    exact (incline_upper n J h θ s _ he x hx).trans
      ((mul_le_mul_of_nonneg_right sz ht').trans q.ceiling)
  · simpa [contour,waveArgument] using sz

end OrdinaryWildThreeHalves.EvenFit.Signed
