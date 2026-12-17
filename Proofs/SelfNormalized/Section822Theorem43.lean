import SelfNormalized.Section822Select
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
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {s H Y r K E c W B a:ℝ} {A':Matrix (Fin p) (Fin p) ℝ}
variable [NeZero n] [NeZero p]

open SelfNormalized.WildCube (curve Parameters Data signedError)
variable {C z η:ℝ} {ν:ProbabilityMeasure ℝ} {β γ:ℝ}

open SelfNormalized.Experiments (wildSingle uniformError)
open SelfNormalized.Specification (matching BandRate bandLog)

/-- The full-sample, single, absolute-maximum part of Theorem 4.3.
No dimension restriction and no auxiliary analytic hypothesis. -/
theorem single_absolute_cubic (wt:matching ν B) (ep:0<η) (eu:η<1/2)
    (mn:0≤M) (kp:0<κ) (ku:κ≤U) (bp:0<b) (rn:0≤ρ) (ru:ρ<1) :
    ∃C S:ℝ,0<C ∧ 0<S ∧
      ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
      Data S M κ U b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*(logSize n p^3/n) := by
  have h:Parameters ν B η (1/4) M κ U b ρ :=
    ⟨wt,ep,eu,by norm_num,by norm_num,mn,kp,ku,bp,rn,ru⟩
  exact (Moving.cubic_iff_linear h).mpr (linear_bound h choose_budgets)

/-- The same result written using the manuscript's class and bound
quantifiers, at the relaxed rate requested for the single rule. -/
theorem theorem43_single (h:Parameters ν B η β M κ U b ρ) :
    BandRate (fun _ _ _ => wildSingle ν .absolute)
      (fun n p=>(bandLog n p)^3/n) η β M κ U b ρ := by
  obtain ⟨C,S,cp,sp,g⟩:=single_absolute_cubic h.weights h.eta_pos h.eta_lt h.moment
    h.lower h.ordered h.freq_pos h.gap_lo h.gap_hi
  refine ⟨C,S,cp,sp,?_⟩
  intro n p _ _ _ P st mo spec gap
  have e:bandLog n p = logSize n p:=by
    unfold bandLog logSize
    rw [Real.log_mul (Nat.cast_ne_zero.mpr (NeZero.ne n)) (Nat.cast_ne_zero.mpr (NeZero.ne p)),add_assoc]
  dsimp only
  rw [e]
  exact g n p P ⟨st,mo,spec,gap⟩

#print axioms single_absolute_cubic
#print axioms theorem43_single

end OrdinaryWildThreeHalves.EvenFit.Signed
