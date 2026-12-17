import SelfNormalized.Section822RankOutside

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
open Section811.Bridge

def rankLow [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (r L η:ℝ) (V:Rows n p→ℝ) (T:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|late4 P A r L x+V x<η/2 ∨
     (rankCenter A r L x∈Icc (η/4) (1-η/4) ∧ late4 P A r L x+V x<1-η/2 ∧
      (sample ν n).real (aboveGap4 r L x (frozenGap4 P A r L x) T)<a)}

def rankHigh [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (ν:ProbabilityMeasure ℝ) (r L η:ℝ) (V:Rows n p→ℝ) (T:Rows n p×Vec n→ℝ)
    (a:ℝ):Set (Rows n p):=
  {x|early4 P A r L x-V x≤η/2 ∨
     (early4 P A r L x-V x≤1-η/2 ∧
      (sample ν n).real (belowGap4 r L x (frozenGap4 P A r L x) T)≤a)}

/-- An unconditional coverage bracket for the actual double procedure. The
Gram-response coefficient is fixed before drawing the multipliers. The
empirical skew coefficient still uses the refitted score. -/
theorem frozen_coverage4
    (wt:weightClass ν B) (match3:Matches ν) (kp:0<κ) (up:0<U)
    (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2) (mn:0≤M) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀r:ℝ, 0<r → r≤topRadius n p L → curve A r∈Icc η (1-η) →
    ∃(V:Rows n p→ℝ) (T:Rows n p×Vec n→ℝ),
      Charge (sample P n) V (C*(logSize n p^3/n)) ∧
      Charge ((sample P n).prod (sample ν n)) T (C*(logSize n p^3/n)) ∧
      ∀a:ℝ,(sample P n).real (rankLow P A ν r L η V T a)-C*(logSize n p^3/n)
          ≤ doubleCoverage (n:=n) P ν η a ∧
        doubleCoverage (n:=n) P ν η a ≤
          (sample P n).real (rankHigh P A ν r L η V T a)+C*(logSize n p^3/n):=by
  obtain ⟨C,cc,h⟩:=frozen_ranks4 wt match3 kp up cp gap ep eu mn L
    (show 0<η/4 by positivity) (by linarith)
  obtain ⟨H,hp,tail⟩:=rank_tail_cost wt kp up ep eu mn L cc
  refine ⟨C+H+1,by positivity,?_⟩
  intro n p _ _ P A data fac r rp rb cent
  have rn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
  have sn:0≤(C+H+1)*(logSize n p^3/n):=by positivity
  by_cases ru:rate n p≤1
  · obtain ⟨V,T,vc,tc,g⟩:=h n p P A data fac ru r rp rb cent
    have cb: C*(logSize n p^3/n) ≤ (C+H+1)*(logSize n p^3/n):=
      mul_le_mul_of_nonneg_right (by linarith) rn
    refine ⟨V,T,⟨vc.meas,vc.nn,vc.int,vc.est.trans cb⟩,
      ⟨tc.meas,tc.nn,tc.int,tc.est.trans cb⟩,?_⟩
    intro a
    have eu':η<1:=by linarith
    constructor
    · refine le_trans (sub_le_self _ sn) (measureReal_mono ?_)
      intro x hx
      obtain ⟨_,b,c⟩:=g x
      refine weak_second_accept ν x ep eu' ?_
      rcases hx with low|⟨mid,bound,below⟩
      · exact Or.inl (lt_of_le_of_lt b low)
      · exact Or.inr ⟨lt_of_le_of_lt b bound,lt_of_le_of_lt (c mid).2 below⟩
    · have z:=(tail n p P A data fac ru r rp rb cent V vc).trans
        (mul_le_mul_of_nonneg_right (by linarith : H≤C+H+1) rn)
      refine le_trans (measureReal_mono ?_) ((measureReal_union_le ..).trans (add_le_add le_rfl z))
      intro x hx
      obtain ⟨b,_,c⟩:=g x
      rcases accept_strict_second ν x ep eu' (a:=a) hx with low|⟨bound,below⟩
      · exact Or.inl (Or.inl (b.trans low))
      · by_cases mid:rankCenter A r L x∈Icc (η/4) (1-η/4)
        · exact Or.inl (Or.inr ⟨b.trans bound,(c mid).1.trans below⟩)
        · exact Or.inr ⟨mid,b.trans bound⟩
  · have z:1≤(C+H+1)*(logSize n p^3/n):=by
      rw [←rate_squared]
      exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_of_not_ge ru))
    refine ⟨fun _=>0,fun _=>0,⟨measurable_const,fun _=>le_rfl,integrable_const _,by simpa using sn⟩,
      ⟨measurable_const,fun _=>le_rfl,integrable_const _,by simpa using sn⟩,?_⟩
    intro a
    exact ⟨(sub_nonpos.mpr (measureReal_le_one.trans z)).trans measureReal_nonneg,
      measureReal_le_one.trans (z.trans (le_add_of_nonneg_left measureReal_nonneg))⟩

end OrdinaryWildThreeHalves.EvenFit.One
