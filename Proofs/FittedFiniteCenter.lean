import PhysicalPopulationShift
import RawFrozenRate
import BareCenterLaw
open Real MeasureTheory Finset Set Filter
open scoped BigOperators Topology ContDiff Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open CubeDensityChart CubeTensorMoments Specification Experiments EmpiricalCube EmpiricalGaussian
open EmpiricalPrice (spectralClass spectralClass_compact)
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

theorem rank_pair_eq (n:ℕ):rankPairWeight n=(n.choose 2:ℝ)/(n:ℝ)^3:=by
  unfold rankPairWeight;rw [show ((sqrt (n:ℝ))⁻¹)^6=(((sqrt (n:ℝ))⁻¹)^2)^3 by ring,show ((sqrt (n:ℝ))⁻¹)^2=rankStep n from rfl,rank_step_eq,inv_pow,div_eq_mul_inv]

/-- The calibrated population coefficients after the exact finite row weights
are substituted. The correction at the true distribution is evaluated for
each level and parent in the same fixed spectral class. -/
theorem fitted_finite_center (p:ℕ){k:ℕ}(F:Frame (p+1) k 4){η:ℝ}(ep:0<η)(s:RankGeometry)(flag:Bool)(χ:AnalyticWidth F s η flag):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→spectralBounds P s.lower s.upper→
    ∀a∈Icc η (1-η),|correctedCenter F χ P a n-(a+(if flag then 0 else canonicalBias (p+1) P a/(n:ℝ)))|≤C*ratePrice n M:=by
  obtain ⟨B,bp,bare⟩:=bare_center_law χ.C χ.q s.lower_pos s.upper_pos ep χ.smooth_q (fun u=>(χ.radius u).1) (fun u=>(χ.radius u).2)
    (fun u hu=>by filter_upwards [χ.open_V.mem_nhds (χ.class_in_V hu)] with v hv;exact χ.agrees_q hv)
  obtain ⟨H,hp,corr⟩:=corrected_population_shift p F ep s flag χ
  refine ⟨B+H,add_pos bp hp,?_⟩
  filter_upwards [bare,corr] with n base shift
  intro _ P M mp std mom sp a ac
  let u:=uncorrectedCenter F χ P a n;let v:=correctedCenter F χ P a n
  let bias:=canonicalBias (p+1) P a;let raw:=sectionTwoSymbol P a
  have b₀:=base P mp std mom sp a ac
  have b₁:|u-(a+(raw+bias)/(n:ℝ))|≤B*ratePrice n M:=by
    convert b₀ using 1 <;> first | rfl | unfold ratePrice;ring
  have b₂:|v-u+(raw+(if flag then bias else 0))/(n:ℝ)|≤H*ratePrice n M:=shift P mp std mom sp a ac
  change |v-(a+(if flag then 0 else bias/(n:ℝ)))|≤_
  have tr:=abs_add_le (u-(a+(raw+bias)/(n:ℝ))) (v-u+(raw+(if flag then bias else 0))/(n:ℝ))
  have join:=tr.trans (add_le_add b₁ b₂)
  convert join using 1
  · congr 1;cases flag <;> simp <;> ring
  · ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.fitted_finite_center
