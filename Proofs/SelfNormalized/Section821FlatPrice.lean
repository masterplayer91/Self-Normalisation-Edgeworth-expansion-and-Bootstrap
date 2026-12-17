import SelfNormalized.Section821Flat
import SelfNormalized.Section821FlipSide
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

theorem denominator_charge (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p], ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s a:ℝ},curve F s∈Icc η (1-η) →
    ∀H:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    (sample P n).real (flipSet n P H a s) ≤ C*(logSize n p^3/n):=by
  obtain ⟨C,cp,b⟩:=flip_side up r0 r1 mn kp ep eu gn
  refine ⟨C+1,by positivity,?_⟩
  intro n p _ _ P κ F data gap fac s a tc H mass
  by_cases e:n=1
  · refine measureReal_le_one.trans (one_le_mul_of_one_le_of_one_le
      (by linarith only [cp]) ?_)
    rw [e,Nat.cast_one,div_one]
    exact one_le_pow₀ (logSize_ge_one _ _)
  have np:=NeZero.pos n
  let i:=n/2
  let j:=n-i
  have split:i+j=n:=by unfold j i;omega
  haveI:NeZero i:=⟨by unfold i;omega⟩
  haveI:NeZero j:=⟨by unfold j i;omega⟩
  haveI:NeZero (i+j):=⟨by omega⟩
  have bi:i+j≤3*i:=by unfold j i;omega
  have bj:i+j≤3*j:=by unfold j i;omega
  have h:(sample P (i+j)).real (flipSet (i+j) P H a s)≤C*(logSize (i+j) p^3/(i+j:ℕ)):=by
    rw [←rate_squared]
    exact b bi bj P F data gap fac tc H mass
  rw [split] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (by rw [←rate_squared];positivity))

/-- Price of replacing the nonlinear statistic by the two linear
inequalities in the empirical first and second products for each j. -/
theorem denominator_bound (up:0<u) (r0:0≤γ) (r1:γ<1) (mn:0≤M)
    (kp:0<U) (ep:0<η) (eu:η<1/2) (gn:0≤G):
    ∃C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p], ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → projectedGap P 1 u γ →
    (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s a:ℝ},curve F s∈Icc η (1-η) →
    ∀H:Table p, a^2*gramMass H^2≤G*logSize 1 p →
    |shiftedCDF n P H a s-(sample P n).real (flatSet n P H a s)| ≤ C*(logSize n p^3/n):=by
  obtain ⟨C,cp,b⟩:=denominator_charge up r0 r1 mn kp ep eu gn
  refine ⟨C+C,by positivity,?_⟩
  intro n p _ _ P κ F data gap fac s a tc H mass
  rw [add_mul]
  exact (flat_compare P H a s).trans (add_le_add (b n p P F data gap fac tc H mass)
    (b n p _ F (rotated (negs p) P data) (rotate_gap (negs p) gap)
      (fun i j=>(fac i j).trans (neg_corr P i j).symm) tc H mass))

end OrdinaryWildThreeHalves.EvenFit.Moving
