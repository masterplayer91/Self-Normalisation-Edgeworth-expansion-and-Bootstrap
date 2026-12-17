import SelfNormalized.Section821OneEnvelope
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge


open Drop

/-- Transfer the probability of the Gram exception and the mean spike
cost directly to the joint refitted conditional deletion cost. -/
theorem spike_drop4 [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {r b₀ b s G F:ℝ} {f:Rows n p→ℝ}
    {E:Set (Rows n p×Vec n)}
    (rp:0<r) (ru:r≤1) (gn:0≤G) (wt:weightClass ν B) (em:MeasurableSet E)
    (bad:((sample P n).prod (sample ν n)).real Eᶜ ≤ G*r^2)
    (ch:Charge (sample P n) f (F*r))
    (bound:∀x w,(x,w)∈E → (∀i,|w i|≤B) → refitDrop ν b₀ b s (x,w)≤f x):
    (∫z,refitDrop ν b₀ b s z ∂((sample P n).prod (sample ν n)))≤(G+F)*r:=by
  let μ:=sample P n
  let ξ:=sample ν n
  let ρ:=μ.prod ξ
  have hw:∀ᵐ w ∂ξ,∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have w':∀ᵐ z ∂ρ,∀i,|z.2 i|≤B:=Measure.quasiMeasurePreserving_snd.ae hw
  have ch':=lift_charge ξ ch
  have it:Integrable (Eᶜ.indicator (fun _=> (1:ℝ))) ρ:=(integrable_const _).indicator em.compl
  have c:=charge_event (n:=n) P ν b₀ b s
  refine (integral_mono_ae c.int (it.add ch'.int) ?_).trans ?_
  · filter_upwards [w'] with z wz
    change _ ≤ Eᶜ.indicator (fun _=> (1:ℝ)) z + f z.1
    by_cases hz:z∈E
    · rw [indicator_of_not_mem (show z∉Eᶜ from not_not.mpr hz),zero_add]
      exact bound z.1 z.2 hz wz
    · rw [indicator_of_mem (show z∈Eᶜ from hz)]
      exact measureReal_le_one.trans (le_add_of_nonneg_right (ch.nn _))
  · rw [integral_add' it ch'.int,integral_indicator em.compl,setIntegral_const,smul_eq_mul,mul_one,add_mul]
    exact add_le_add (bad.trans (mul_le_mul_of_nonneg_left (by nlinarith : r^2≤r) gn)) ch'.est

end OrdinaryWildThreeHalves.EvenFit.One
