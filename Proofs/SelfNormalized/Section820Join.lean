import SelfNormalized.Section820ProxyLaw
import SelfNormalized.Section820OneEvent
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

theorem weaken_data {P:ProbabilityMeasure (Vec p)} (d:dataClass P M κ U) (kp:0<κ) (mn:0≤M) :
    dataClass P (M+B^4*M) (κ/4) U:=by
  constructor
  · intro i
    obtain ⟨a,b,c₀,f⟩:=d.1 i
    exact ⟨a,b,c₀,f.trans (le_add_of_nonneg_right (by positivity))⟩
  · intro z
    exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [kp]:κ/4≤κ)
      (sum_nonneg fun _ _=>sq_nonneg _)).trans (d.2 z).1,(d.2 z).2⟩

theorem joined_regular [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {M₁ b₀ b R S:ℝ} (bp:0<b) (sp:0<S)
    (band:((sample P n).prod (sample ν n)).real
      {z|bandProxy b₀ b z.1 z.2 ∈ originalLinearBandBad M₁ (κ/4) B b R 0}≤S*rate n p^2)
    (mid:rate n p≤1 → ((sample P n).prod (sample ν n)).real
      {z|¬BothGoodMid P b₀ b Q z.1 (resample z.1 z.2)}≤12*rate n p^2):
    ((sample P n).prod (sample ν n)).real
      {z|¬regular M₁ (κ/4) B b R Q P (bandProxy b₀ b z.1 z.2)}≤(S+12)*(logSize n p^3/n):=by
  rw [←rate_squared]
  by_cases ru:rate n p≤1
  · have e:= (measureReal_union_le (μ:=(sample P n).prod (sample ν n))
        {z|bandProxy b₀ b z.1 z.2 ∈ originalLinearBandBad M₁ (κ/4) B b R 0}
        {z|¬BothGoodMid P b₀ b Q z.1 (resample z.1 z.2)}).trans
        (add_le_add band (mid ru))
    rw [←add_mul] at e
    refine le_trans (measureReal_mono ?_) e
    intro z hz
    by_cases h:bandProxy b₀ b z.1 z.2 ∈ originalLinearBandBad M₁ (κ/4) B b R 0
    · exact Or.inl h
    · exact Or.inr fun g=>hz ⟨h,proxy_good bp.le g⟩
  · exact measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (by linarith) (one_le_pow₀ (le_of_not_ge ru)))

theorem charge_join {Ω:Type} [MeasurableSpace Ω] {μ:Measure Ω} [IsProbabilityMeasure μ]
    {E:Set Ω} {f:Ω→ℝ} {a d r:ℝ} (ap:0<a) (dp:0<d) (rn:0≤r)
    (e:μ.real E≤a*r) (c:Charge μ f (d*r)):
    ∃g:Ω→ℝ, Charge μ g (2*(a+d)*r) ∧ (∀x,f x≤g x) ∧ ∀x∈E,1≤g x:=by
  rw [mul_assoc]
  exact charge_bad (e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right dp.le) rn))
    (show Charge μ f ((a+d)*r) from ⟨c.meas,c.nn,c.int,
      c.est.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ap.le) rn)⟩)

theorem clamp_range (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b:ℝ) (x:Rows n p) (t:ℝ):
    clippedFormula P A b x t∈Icc (0:ℝ) 1:=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

end OrdinaryWildThreeHalves.EvenFit.One
