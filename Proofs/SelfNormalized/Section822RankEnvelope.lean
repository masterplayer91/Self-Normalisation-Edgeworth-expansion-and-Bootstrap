import SelfNormalized.Section822RankCoverage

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
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- The Gaussian factor and a valid comparison window are constructed
for every admissible row law. Its lower endpoint is the absolute cube
radius at level η. The double procedure still uses the one-sided score. -/
theorem frozen_envelope4 (wt:matching ν B) (kp:0<κ) (ku:κ≤U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M):
    ∃C L:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U →
    ∃A:Matrix (Fin p) (Fin p) ℝ,
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) ∧
    let s:=factorRadius A η
    0<s ∧ s≤topRadius n p L ∧ curve A s=η ∧
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (rankLow P A ν s L η V W a) - C*(logSize n p^3/n) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (rankHigh P A ν s L η V W a) + C*(logSize n p^3/n):=by
  have up:=kp.trans_le ku
  obtain ⟨c,cp,gap⟩:=gap_of_density wt.1
  have w:weightClass ν B:=⟨wt.2.2.1,wt.2.2.2.1,wt.2.1⟩
  let L:=gaussianSaddleCap (η/2)
  have ln:0≤L:=sqrt_nonneg _
  obtain ⟨C,cc,h⟩:=frozen_coverage4 w wt.2.2.2.2 kp up cp gap ep eu mn L
  obtain ⟨r,rp,low⟩:=positive_center (M:=M) (κ:=κ) up ep eu
  refine ⟨C,L,cc,?_⟩
  intro n p _ _ P data
  obtain ⟨std,spec⟩:=gaussian_class_from_data P data
  obtain ⟨A,fac⟩:=SelfNormalized.Manuscript.exists_gaussian_factor P kp.le spec
  let s:=factorRadius A η
  have he:η∈Icc η (1-η):=⟨le_rfl,by linarith⟩
  have hit:curve A s=η:=reference_level P A std fac ep he
  have tc:curve A s∈Icc η (1-η):=by rw [hit];exact he
  have sp:0<s:=(div_pos rp (root_pos p)).trans_le (low p P A data fac s tc)
  have b:|s|≤L*√(logSize 1 p):=gaussian_central_absolute P A data fac
    (half_pos ep) (by linarith) (Move.central_abs A ep tc)
  have d:logSize 1 p≤logSize n p:=by
    simp only [logSize,Nat.cast_one,log_one]
    linarith only [Real.log_natCast_nonneg n]
  have sb:s≤topRadius n p L:=(le_abs_self s).trans (b.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt d) ln))
  exact ⟨A,fac,sp,sb,hit,h n p P A data fac s sp sb tc⟩

#print axioms double_envelope4


#print axioms frozen_ranks
#print axioms frozen_envelope4

end OrdinaryWildThreeHalves.EvenFit.One
