import SelfNormalized.Section818Decision
import SelfNormalized.Section818Quadratic
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)
open SelfNormalized.WildCube (PointwiseMSE bracket_cost_mean bracketCost bracket_or_cost bracket_cost_pos)

/-- Project the observed maximum onto two deterministic Gaussian quantiles.
This operation is used only in the proof. -/
def projected (A:Matrix (Fin p) (Fin p) ℝ) (a d m:ℝ):=
  max (factorRadius A (a-d)) (min m (factorRadius A (a+d)))

theorem projection_geometry [NeZero p] {η a d:ℝ} (ep:0<η)
    (dp:0<d) (du:d≤η/2) {P:ProbabilityMeasure (Vec p)}
    (A:Matrix (Fin p) (Fin p) ℝ) (std:SelfNormalized.Specification.standardRows P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ha:a∈Icc η (1-η)) (m:ℝ):
    let t:=projected A a d m
    |curve A t-a| ≤ d ∧
    (factorRadius A (a-d) ≤ m → t≤m) ∧
    (m≤factorRadius A (a+d) → m≤t):=by
  let l:=factorRadius A (a-d)
  let r:=factorRadius A (a+d)
  have lo:curve A l=a-d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hi:curve A r=a+d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have lr:l≤r:=le_of_not_gt fun z=>by linarith only [lo,hi,dp,curve_mono A z.le]
  intro t
  have tl:l≤t:=le_max_left ..
  have tr:t≤r:=max_le lr (min_le_right ..)
  refine ⟨abs_le.mpr ⟨by linarith only [lo,curve_mono A tl],by linarith only [hi,curve_mono A tr]⟩,?_,?_⟩
  · exact fun h=>max_le h (min_le_left ..)
  · exact fun h=>le_trans (le_min le_rfl h) (le_max_right ..)

def lowerTest [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c a d:ℝ) (W:Rows n p→ℝ) : Set (Rows n p):=
  {x|let m:=maximum .absolute x
     m≤factorRadius A (a+d) ∧ gramRank P A c x (projected A a d m)+W x<a}

def upperTest [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c a d:ℝ) (W:Rows n p→ℝ) : Set (Rows n p):=
  {x|let m:=maximum .absolute x
     m<factorRadius A (a-d) ∨ gramRank P A c x (projected A a d m)-W x≤a}

theorem projected_decision [NeZero n] [NeZero p] {η a d:ℝ}
    (ac:(ν:Measure ℝ)≪volume) (ep:0<η)
    (dp:0<d) (du:d≤η/2) {P:ProbabilityMeasure (Vec p)}
    (A:Matrix (Fin p) (Fin p) ℝ) (std:SelfNormalized.Specification.standardRows P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ha:a∈Icc η (1-η)) {x:Rows n p} {W:Rows n p→ℝ}
    (q:∀t:ℝ,|curve A t-a|≤d → 0<t ∧ |wildCDF ν t x-gramRank P A c x t| ≤ W x):
    (x∈lowerTest P A c a d W → maximum .absolute x ≤ fitted ν a x) ∧
    (maximum .absolute x ≤ fitted ν a x → x∈upperTest P A c a d W):=by
  let m:=maximum .absolute x
  let t:=projected A a d m
  obtain ⟨ok,lo,hi⟩:=projection_geometry ep dp du A std fac ha m
  obtain ⟨tp,bd⟩:=q t ok
  have b:=fitted_directions ac (ep.trans_le ha.1) (by linarith only [ha.2,ep]:a<1) x tp
  constructor
  · rintro ⟨mr,pass⟩
    change gramRank P A c x t+W x<a at pass
    refine le_trans (hi mr) (le_of_not_gt ?_)
    intro fail
    linarith only [(abs_le.mp bd).2,b.2 fail,pass]
  · intro pass
    rcases lt_or_ge m (factorRadius A (a-d)) with low|high
    · exact Or.inl low
    · right
      change gramRank P A c x t-W x≤a
      linarith only [(abs_le.mp bd).1,b.1 ((lo high).trans pass)]

end OrdinaryWildThreeHalves.EvenFit
