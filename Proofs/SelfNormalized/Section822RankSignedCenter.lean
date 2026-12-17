import SelfNormalized.Section822RankSignedEnvelope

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
open SelfNormalized.Specification (matching)

def lowDimension (U η:ℝ):=⌈centralDimension U (η/2)⌉₊

/-- Whenever a central one-sided comparison point can be at most one,
the dimensional bound needed by the signed sieve is automatic. -/
theorem low_dimension [NeZero p] (data:dataClass P M κ U) (up:0<U)
    (ep:0<η) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:η/2≤gaussianMaxCDF A t) (tu:t≤1):
    p≤lowDimension U η:=by
  by_contra! e
  have d:centralDimension U (η/2)≤p:=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr e.le)
  have h:=(central_above_envelope P A data fac up (half_pos ep) cent d).trans tu
  have j:=pow_le_pow_left₀ (sqrt_nonneg _) h 2
  rw [sq_sqrt (by positivity)] at j
  linarith only [j,sq_nonneg (lowerEnvelope p (centralOffset U (η/2)))]

/-- No fixed-p hypothesis is required when a low central comparison is
needed. In that regime the signed envelope is uniform, with constants
depending only on the parameters of the law class and the level band. -/
theorem signed_low_envelope (wt:matching ν B) (kp:0<κ) (ku:κ≤U)
    (ep:0<η) (eu:η<1/2) (mn:0≤M):
    ∃C L:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p)),
    dataClass P M κ U →
    (∃F:Matrix (Fin p) (Fin p) ℝ,
     (∀i j,(∑l,F i l*F j l)=WildCountSupport.Specification.correl P i j) ∧
      ∃t:ℝ,t≤1 ∧ η/2≤gaussianMaxCDF F t) →
    ∃A:Matrix (Fin p) (Fin p) ℝ,
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) ∧
    let s:= -topRadius n p L
    (∀t,gaussianMaxCDF A t∈Icc (η/2) (1-η/2) → t∈Icc s (topRadius n p L)) ∧
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (signedLow P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (signedHigh P A ν s L η V W a):=by
  obtain ⟨C,L,cp,f⟩:=signed_envelope4 wt kp ku ep eu mn (lowDimension U η)
  refine ⟨C,L,cp,?_⟩
  rintro n p _ _ P data ⟨F,fac,t,tu,cent⟩
  exact f n p P data (low_dimension data (kp.trans_le ku) ep F fac cent tu)

#print axioms signed_low_envelope

end OrdinaryWildThreeHalves.EvenFit.One
