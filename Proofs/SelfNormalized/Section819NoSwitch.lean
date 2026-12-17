import SelfNormalized.Section819Contribution
import SelfNormalized.Section817PopNear
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

/-- Under a zero response there is a cubic bound on the probability of
disagreement itself. This result uses only fourth moments. -/
theorem zero_switch (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8):
    ∃K:ℝ,0<K ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    (∀(x:Rows n p) (t:ℝ),0<t → gramRank P A c x t=curve A t) →
    ∀a∈Icc η (1-η),
    (sample P n).real (changed ν a (factorRadius A a)) ≤ K*(logSize n p^3/n):=by
  obtain ⟨K,d,kp,dp,_,sw⟩:=switching_bound h cp cu
  refine ⟨K,kp,?_⟩
  intro n p _ _ P A data fac zero a ha
  have empty:dominatesRank (n:=n) P A c a d=∅:=by
    refine Set.eq_empty_iff_forall_not_mem.mpr ?_
    intro x bad
    rcases bad with ⟨t,tp,_,q⟩|⟨mp,_,q⟩
    · rw [zero x t tp,sub_self,abs_zero] at q
      exact (not_le.mpr (half_pos dp)) q
    · rw [zero x _ mp,sub_self,abs_zero,mul_zero] at q
      exact (not_lt.mpr (abs_nonneg _)) q
  simpa only [empty,measureReal_empty,zero_add] using sw n p P A data fac a ha

theorem crossing_price [NeZero p] (ν:ProbabilityMeasure ℝ) (n:ℕ)
    (P:ProbabilityMeasure (Vec p)) (a s:ℝ):
    |crossing ν n P a s| ≤ (sample P n).real (changed ν a s):=by
  unfold crossing
  exact abs_le.mpr ⟨by
    rw [neg_le_sub_iff_le_add]
    exact (measureReal_mono (fun _ hx=>Or.inr hx: {x:Rows n p|fitted ν a x<maximum .absolute x ∧ maximum .absolute x≤s} ⊆ changed ν a s)).trans
      (le_add_of_nonneg_left measureReal_nonneg),
    (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (fun _ hx=>Or.inl hx))⟩

end OrdinaryWildThreeHalves.EvenFit
