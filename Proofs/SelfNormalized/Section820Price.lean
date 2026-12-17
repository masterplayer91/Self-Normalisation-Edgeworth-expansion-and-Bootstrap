import SelfNormalized.Section820Layer
import SelfNormalized.Section819FixedGlobal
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



/-- Deterministic duality. The signs are chosen after the coefficients are
fixed, without consulting a sample of rows. -/
theorem response_dual (f:Table p→ₗ[ℝ]ℝ) (C:ℝ)
    (b:∀X:Table p,(∀i j,|X i j|≤1) → |f X|≤C):
    (∑i,∑j,|coefficients f i j|)≤C:=by
  let X:Table p:=fun i j=> if coefficients f i j<0 then -1 else 1
  have bu:∀i j,|X i j|≤1:=by
    intro i j;unfold X;split <;> simp
  have e:f X=∑i,∑j,|coefficients f i j|:=by
    rw [apply_table]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    unfold X
    split_ifs with h
    · rw [abs_of_neg h];ring
    · rw [abs_of_nonneg (le_of_not_gt h),mul_one]
  exact e.ge.trans ((le_abs_self _).trans (b _ bu))

def priceConst (κ U η:ℝ):=maskFactor κ U (windowCap κ η)*sumBudget U (η/2) (exp 4)

theorem price_const_nn (kp:0<κ) (U η:ℝ):0≤priceConst κ U η:=by
  apply mul_nonneg (mask_factor_nn kp U _)
  unfold sumBudget;positivity

theorem price_norm [NeZero p]
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (eu:η<1/2) (tc:curve A t∈Icc (η/2) (1-η/2)) (n:ℕ):
    (∑i,∑j,|priceTable n P A Finset.univ t i j|)≤priceConst κ U η * logSize 1 p:=by
  have tu:|t|≤windowCap κ η*√(logSize 1 p):=(window_bound (n:=1) data fac kp ep eu tc).2.1
  apply response_dual
  intro X bu
  exact (response_energy data kp up A fac (half_pos ep) tc X bu tu _).trans_eq (by unfold priceConst;ring)

end OrdinaryWildThreeHalves.EvenFit
