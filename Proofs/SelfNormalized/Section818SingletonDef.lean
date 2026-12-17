import Theorem43SingleEven
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
set_option maxHeartbeats 1400000
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
variable {n p k : ℕ} {M κ U Q L z s t D : ℝ} {P:ProbabilityMeasure (Vec p)}
  {A:Matrix (Fin p) (Fin p) ℝ}

def bill (D:ℝ) (d:Vec n) := ((∑ i,d i^2)-1)^2+D*(∑ i,d i^4)

theorem bill_nn (dn : 0≤D) (d : Vec n) : 0 ≤ bill D d := by unfold bill; positivity

def gramPrice (Q : ℝ) := 1+Q^2
theorem gramPrice_one (Q:ℝ) : 1 ≤ gramPrice Q := le_add_of_nonneg_right (sq_nonneg _)

end OrdinaryWildThreeHalves.EvenFit.Scatter
