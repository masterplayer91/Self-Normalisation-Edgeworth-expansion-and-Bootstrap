import SelfNormalized.Section822PolyBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open Section813 Motion Section811
set_option maxHeartbeats 2600000

namespace BlockGrowth

theorem width_growth (L ρ:ℝ): BlockGrowth (fun k=>width k L ρ):=by
  unfold width
  exact (((((const 208).mul (index.pow 2)).mul (const ((1+L)^2))).mul
    (index.add (const 1))).div (cushion (slack ρ)^2)).sqrt

theorem motion_growth (κ U W L ρ:ℝ):BlockGrowth (fun k=>motionFee k κ U W L ρ):=by
  unfold motionFee
  exact ((((const 4).mul index).mul (const
    (2*(1/κ+|log (√(π/((1/U)/2)))|+1)+1/κ))).mul (width_growth L ρ)).mul (const (1+W))

theorem integral_growth {a:ℝ} (ap:0<a):BlockGrowth (fun k=>fitIntegral k a):=by
  unfold fitIntegral
  exact (const (fitAbsorb a)).mul (rpow_half (π/fitRate a) (by unfold fitRate;positivity))

theorem cost_growth:BlockGrowth (fun k=>cost ((k:ℝ)/32)):=by
  unfold cost tangentTaylorConstant
  exact ((const (exp 1+4)).add exp32).add
    (((const ((4+exp 1)*exp 1)).add exp32).add (const 5))

theorem price_growth (L M:ℝ):BlockGrowth (fun k=>Motion.price k L M):=by
  unfold Motion.price
  exact (const L).add ((const 2).add ((const 2).mul (index.mul (index.mul (const M)))))

theorem fare_growth (A E L M:ℝ) (i:ℕ):BlockGrowth (fun k=>
    fare ((k:ℝ)/32) (2*((k:ℝ)*A)) E (Motion.price k L M) i):=by
  unfold fare
  have h:=(const 2).mul ((const 2).mul (index.mul (const A)))
  exact (cost_growth.mul (((const 64).mul (h.pow i)).add (const E))).mul (price_growth L M)

theorem leading_growth (A E L M:ℝ):BlockGrowth (fun k=>
    leading ((k:ℝ)/32) (2*((k:ℝ)*A)) E (Motion.price k L M)):=by
  unfold leading
  have h:=(const 2).mul (index.mul (const A))
  exact ((const (exp 1)).mul ((fare_growth A E L M 4).add ((const 16).mul (h.pow 4)))).add
    (((const (exp 1)).mul (fare_growth A E L M 3)).pow 2)

theorem multiplier_growth (A E L M a κ U:ℝ) (ap:0<a):BlockGrowth (fun k=>
    multiplier k ((k:ℝ)*A) E ((k:ℝ)/32) L M a κ U):=by
  unfold multiplier
  exact (((const (exp 1)).mul ((const (exp 1)).mul (leading_growth A E L M))).mul
    ((integral_growth ap).add (const (2*25^6)))).mul (geometric (geom κ U))

end BlockGrowth

/-- The strict-orthant coefficient is uniformly bounded by a geometric
sequence in the number of coordinates in the intersection. -/
theorem blockConstant_geometric (A E L M a κ U W ρ:ℝ) (ap:0<a):
    ∃ z:ℝ, 0≤z ∧ ∀ k:ℕ, 1≤k →
      blockConstant k ((k:ℝ)*A) E ((k:ℝ)/32) L M a κ U W ρ ≤ z^k:=by
  obtain ⟨z,zn,h⟩:=((BlockGrowth.const 3).mul
    (BlockGrowth.multiplier_growth A E L M a κ U ap)).add (BlockGrowth.motion_growth κ U W L ρ)
  exact ⟨z,zn,fun k hk=>(le_abs_self _).trans (h k hk)⟩

#print axioms blockConstant_geometric

end OrdinaryWildThreeHalves.EvenFit.Signed
