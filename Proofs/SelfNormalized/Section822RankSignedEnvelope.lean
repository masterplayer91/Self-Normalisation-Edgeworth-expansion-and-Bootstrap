import SelfNormalized.Section822RankSignedRanks

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



open DoubleWild
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube (reference_level)
open SelfNormalized.Specification (matching)

/-- The signed comparison window contains every central one-sided Gaussian
quantile, including negative quantiles. The constant may depend on N. -/
theorem signed_envelope4 (wt:matching ν B) (kp:0<κ) (ku:κ≤U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (N:ℕ):
    ∃C L:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U → p≤N →
    ∃A:Matrix (Fin p) (Fin p) ℝ,
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) ∧
    let s:= -topRadius n p L
    (∀t,gaussianMaxCDF A t∈Icc (η/2) (1-η/2) → t∈Icc s (topRadius n p L)) ∧
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (signedLow P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (signedHigh P A ν s L η V W a):=by
  have up:=kp.trans_le ku
  obtain ⟨c,cp,gap⟩:=gap_of_density wt.1
  have w:weightClass ν B:=⟨wt.2.2.1,wt.2.2.2.1,wt.2.1⟩
  let L:=gaussianSaddleCap (η/2)
  have ln:0≤L:=sqrt_nonneg _
  let Y:=L*√(logSize 1 N)
  obtain ⟨C,cc,h⟩:=signed_coverage w wt.2.2.2.2 kp up cp gap ep eu mn N Y L ln
  refine ⟨C,L,cc,?_⟩
  intro n p _ _ P data dim
  obtain ⟨std,spec⟩:=gaussian_class_from_data P data
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P kp.le spec
  let r:=factorRadius A η
  have he:η∈Icc η (1-η):=⟨le_rfl,by linarith⟩
  have hit:curve A r=η:=reference_level P A std fac ep he
  have tc:curve A r∈Icc η (1-η):=by rw [hit];exact he
  have small:|r|≤L*√(logSize 1 p):=gaussian_central_absolute P A data fac
    (half_pos ep) (by linarith) (Move.central_abs A ep tc)
  have pn:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have d:logSize 1 p≤logSize 1 N:=by
    unfold logSize
    linarith only [Real.log_le_log pn (Nat.cast_le.mpr dim)]
  have cap:|r|≤Y:=small.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt d) ln)
  refine ⟨A,fac,?_,h n p P A data dim fac r (radius_nonneg A ep tc) cap tc⟩
  intro t mid
  exact abs_le.mp (gaussian_central_absolute (n:=n) P A data fac (half_pos ep)
    (by linarith) mid)

#print axioms floor_obstruction
#print axioms signed_envelope4

end OrdinaryWildThreeHalves.EvenFit.One
