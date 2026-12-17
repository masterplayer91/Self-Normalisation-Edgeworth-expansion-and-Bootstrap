import SelfNormalized.Section822Original
import SelfNormalized.Section822Normal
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
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)
variable {Y:ℝ}

def movement (k:ℕ) (κ U s d:ℝ) :=
  (k:ℝ)*(2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ)*(2*d)*(1+|s|)

theorem reference_shift (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (J:Fin k↪Fin p)
    {s d:ℝ} (dn:0≤d) (sm:2*d≤(1+|s|)/2) (md:movement k κ U s d≤1) :
    ∀t:ℝ,|t-s|≤2*d →
    |reference P J t - reference P J s| ≤ 2*movement k κ U s d*reference P J s := by
  intro t h
  have sp:=(population_block_inverse_spectrum P data kp up J).2.2.2
  have g:=WildOrthantGeometry.gaussian_orthant_relative_shift
    ((blockPopulation P J)⁻¹:Matrix (Fin k) (Fin k) ℝ)
    (one_div_pos.mpr up) (one_div_nonneg.mpr kp.le)
    (fun z=>(sp z).1) (fun z=>(sp z).2) (flatCut s) (flatCut (t-s))
    (abs_nonneg s) (show 0≤2*d by positivity) (fun _=>le_rfl) (fun _=>h) sm md
  rw [show flatCut (k:=k) s+flatCut (t-s)=flatCut t by
    funext j;change s+(t-s)=t;ring] at g
  exact g

theorem price_positive (n p k:ℕ) {K E a:ℝ} (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M)
    (ap:0<a) (kp:0<κ) (up:0<U) (Y ρ c:ℝ) :
    0≤priceOrtho n p k K E c L M a κ U Y ρ := by
  have cz:=costK_nn n p k kn en c ln mn
  unfold priceOrtho integralK geom fitIntegral fitAbsorb fitRate;positivity

end OrdinaryWildThreeHalves.EvenFit.Signed
