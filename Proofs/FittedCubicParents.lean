import NativeFiniteParents
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalReservoir EmpiricalCube EmpiricalCalibration PolynomialBandShift
open TrueBoundedComponent EmpiricalMoments OrdinaryCLT EmpiricalRankEvents

theorem level_fit_support {p n k d:ℕ}[NeZero n]{F:Frame p k d}{x:Rows n p}
    {κ Λ b G ρ:ℝ}(fit:LevelFit F x κ Λ b G ρ):
    ∀ᵐz ∂(standardizedFitted x (varianceScale x):Measure (Vec p)),‖z‖≤4*sqrt (n:ℝ):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have rp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have r1:1≤sqrt (n:ℝ):=by simpa using sqrt_le_sqrt (by exact_mod_cast NeZero.one_le:(1:ℝ)≤n)
  change ∀ᵐz ∂(EmpiricalTwoBands.indexLaw n).map (cubeRows x),‖z‖≤_
  apply (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
  apply ae_of_all
  intro i
  have rr:=fit.row i
  rw [inv_mul_eq_div,div_le_one rp] at rr
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro j
  have id:centered x i j=x i j-fittedMean x j:=by dsimp only [centered,fittedMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul];ring
  change |varianceScale x j*centered x i j|≤4*sqrt (n:ℝ)
  rw [abs_mul,id,abs_of_nonneg (by linarith only [(fit.scale j).1])]
  have row:=((abs_sub ..).trans (add_le_add ((abs_coord _ _).trans rr) ((abs_coord _ _).trans fit.avg)) : |x i j-fittedMean x j|≤sqrt (n:ℝ)+1)
  exact (mul_le_mul (fit.scale j).2 row (abs_nonneg _) (by norm_num)).trans (by linarith)

/-- After each empirical generation, supply the exact native source and a
fourth-moment budget linear in the price of the fitting data. -/
theorem fitted_cubic_source {p n k d:ℕ}[NeZero p][NeZero n]{F:Frame p k d}{x:Rows n p}
    {κ Λ b G ρ:ℝ}(kp:0<κ)(fit:LevelFit F x κ Λ b G ρ):
    let P:=standardizedFitted x (varianceScale x);let X:=capRow (p:=p) (4*sqrt (n:ℝ))
    ∃A:Matrix (Fin p) (Fin p) ℝ,NativeInputs (n:=n) P F X A 5 b G ρ κ Λ (8*(1+p*rowFourth x)/(n:ℝ)):=by
  simpa only [show (1:ℝ)+4=5 by norm_num] using native_bounded_parent (n:=n) _ (D:=4) (by norm_num) kp F fit.standard fit.moment fit.spectral fit.window (level_fit_support fit)
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.fitted_cubic_source
