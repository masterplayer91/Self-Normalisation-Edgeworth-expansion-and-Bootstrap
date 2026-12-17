import SelfNormalized.Section821OneAdaptive
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}

open DoubleWild

def acceptLow [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|late P A s L x+V x<η/2 ∨
     (late P A s L x+V x<1-η/2 ∧ (sample ν n).real (possible P A s L W x)<a)}

def acceptHigh [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (s L η:ℝ) (V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|early P A s L x-V x≤η/2 ∨
     (early P A s L x-V x≤1-η/2 ∧ (sample ν n).real (certain P A s L W x)≤a)}

/-- Coverage bounds for every level simultaneously, including ties and
scores outside the comparison interval. This bound uses no inverse width. -/
theorem adaptive_coverage
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (an:0≤M₆) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0<s → s≤topRadius n p L → curve A s∈Icc η (1-η) →
    ∃(V:Rows n p→ℝ) (W:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) W (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (acceptLow P A ν s L η V W a) ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤ (sample P n).real (acceptHigh P A ν s L η V W a):=by
  obtain ⟨C,cc,h⟩:=adaptive_ranks wt match3 kp up cp gap ep eu mn an L
  refine ⟨C,cc,?_⟩
  intro n p _ _ P A data fac s sp sb tc
  obtain ⟨V,W,vc,wc,g⟩:=h n p P A data fac s sp sb tc
  refine ⟨V,W,vc,wc,?_⟩
  intro a
  have eu':η<1:=by linarith
  constructor
  · refine measureReal_mono ?_
    intro x hx
    obtain ⟨_,r,_,f⟩:=g x
    refine weak_second_accept ν x ep eu' ?_
    rcases hx with low|⟨bound,below⟩
    · exact Or.inl (lt_of_le_of_lt r low)
    · exact Or.inr ⟨lt_of_le_of_lt r bound,lt_of_le_of_lt f below⟩
  · refine measureReal_mono ?_
    intro x hx
    obtain ⟨r,_,f,_⟩:=g x
    rcases accept_strict_second ν x ep eu' (a:=a) hx with low|⟨bound,below⟩
    · exact Or.inl (r.trans low)
    · exact Or.inr ⟨r.trans bound,f.trans below⟩

end OrdinaryWildThreeHalves.EvenFit.One
