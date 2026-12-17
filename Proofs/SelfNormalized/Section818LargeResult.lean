import SelfNormalized.Section818LargeCross
import SelfNormalized.Section818RealWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open SelfNormalized.WildCube (Parameters Data curve)

/-- Simultaneous retained strict tangent CDF expansion at all positive thresholds
in the window. One exceptional event covers all thresholds. This compares
the genuine unsmoothed tangent law to the signed affine sieve. -/
theorem tangent_CDF_crossing {η β u γ L M₀: ℝ}
    (h : Parameters ν B η β M κ U u γ) (cp : 0 < c) (cu : c ≤ 1/8) (ln:0≤L) (m₀:1≤M₀) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      M₀ * |tangentCDF ν c x t-affineCDF P A c x t| < FineStrip.boundary s x := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  obtain ⟨α,a1,e⟩:=real_tilt_all (κ:=κ) (U:=U) wt h.moment cp (by linarith:c≤1) ln
  obtain ⟨K,kp,win⟩:=tangent_window_crossing h cp cu L m₀ a1
  refine ⟨K+6,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  obtain ⟨E,ee,inside⟩:=win n p P A data fac s central
  obtain ⟨F,ff,cap⟩:=e n p P (Move.design data)
  refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans_eq
    (by rw [←add_mul,rate_squared])),?_⟩
  intro x hx t tpos near high sh en
  exact inside x (fun z=>hx (Or.inl z)) t tpos near high sh en
    (cap x (fun z=>hx (Or.inr z)) t high sh)


end OrdinaryWildThreeHalves.EvenFit
end
