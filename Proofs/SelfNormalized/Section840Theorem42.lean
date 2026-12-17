import SelfNormalized.Section840Retained
import SelfNormalized.Section840ChooseApply
import SelfNormalized.Section840SignedTransfer
import SelfNormalized.Section840Measurable
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.Signed
variable {V:Fin k→Vec p} {E:Set (Vec p)} {μ:ℝ} {Y:Vec p→ℝ} {g:ℝ} {I:Fin k→Fin p}
set_option maxHeartbeats 6000000

open Base (sample)
open Response (stretch)

/-- The intersection estimate is uniform in the central point, the
covariance factor and all the levels to be calibrated. -/
theorem population_estimate {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1) (c:ℝ) (cp:0<c):
    ∃z r A δ:ℝ,0≤z ∧ 0<r ∧ 0≤A ∧ 0<δ ∧
    ∀ν:ProbabilityMeasure ℝ,boundedWeights ν B →
    ∀(n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    Strip.projectedGap P (order n) u ρ → hdRate n p<δ →
    PopulationTest P F n ν M κ K η c a r z A:=by
  obtain ⟨H,L,q,z,r,δ,hn,ln,qo,zn,rp,dp,choose⟩:=select_central mn kn kp ep eu bt gu gr ru c cp
  have wn:=zero_le_one.trans weight_one
  have co:=poly_one kn qo mn hn ln
  refine ⟨(1+z)*Response.weight,r,200*polynomialPrice κ q M H L,δ,
    by positivity,rp,mul_nonneg (by norm_num) (zero_le_one.trans co),dp,?_⟩
  intro ν wt n p _ _ P F a gap small s f w l lp sz W g Y X J jn ju
  obtain ⟨hi,gb,hy,sc,chooseJ⟩:=choose ν wt n p P F a small s f w lp sz
  obtain ⟨G,fee⟩:=chooseJ J jn ju
  exact retained_upper w.cen mn hy ln hn sc qo hi gb gap gu gr ru zn rp jn G fee

theorem full_coverage {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1) :
    ∃ C:ℝ,0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (a:ℝ),
    dataClass P M κ K → Strip.projectedGap P (order n) u ρ → 2*η≤a → a≤1-2*η →
    target ν P n η a≤C*hdRate n p:=by
  have proof:=double_wild_ready mn kn kp ep eu bt gu gr ru hac wt mm
    (fun c cp=>by
      obtain ⟨z,r,A,δ,zn,rp,an,dp,bound⟩:=population_estimate mn kn kp ep eu bt gu gr ru c cp
      exact ⟨z,r,A,δ,zn,rp,an,dp,bound ν wt⟩)
  obtain ⟨C,cp,all⟩:=proof
  refine ⟨C,cp,?_⟩
  intro n p _ _ P a law cr lo hi
  obtain ⟨F,fac⟩:=has_factor law kn
  exact all n p P F a law fac cr lo hi

/-- Theorem 4.2. For the upper maximum of self-normalized sums, the
ordinary, fully recomputed double wild rule has uniform coverage error
of order D³/n. The parameter η is the margin of the target levels.
The inner calibration searches [η/2,1-η/2]. -/
theorem theorem_4_2 {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (hac:(ν:Measure ℝ)≪volume) (wt:boundedWeights ν B) (mm:(∫z,z^3 ∂(ν:Measure ℝ))=1) :
    ∃ C:ℝ,0<C ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ K →
    Strip.projectedGap P ⌈5*(1+log (n:ℝ))⌉₊ u ρ →
    sSup ((fun a:ℝ=>|(sample P n).real {x|wildDouble ν .upper x η a}-a|) ''
      Set.Icc η (1-η)) ≤ C * ((1+log (n:ℝ)+log (p:ℝ))^3/(n:ℝ)):=by
  obtain ⟨C,cp,ub⟩:=full_coverage mn kn kp (half_pos ep) (by linarith) bt gu gr ru hac wt mm
  unfold target at ub
  simp only [show 2*(η/2)=η by ring] at ub
  refine ⟨C,cp,?_⟩
  intro n p _ _ P law cr
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr (show η≤1-η by linarith)).image _
  · rintro _ ⟨a,⟨lo,hi⟩,rfl⟩
    exact ub n p P a law cr lo hi

-- The project audit checks the declaration and its dependencies.

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
