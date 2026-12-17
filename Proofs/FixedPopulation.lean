import FixedCentralAssembly
import FixedSup
import AdaptiveFixed
open MeasureTheory Set Filter Real
open scoped BigOperators Topology symmDiff
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments RowCoefficient

theorem native_curvature_population (p:ℕ) {q M b ρ:ℝ} (q3:3≤q) (q4:q≤4) (M0:0≤M) (bp:0<b) (r0:0≤ρ) (r1:ρ<1):
    NativeCurvature p q M b ρ :=by
  let ρ':=(1+ρ)/2
  obtain ⟨C,Cp,h⟩:=AdaptiveMarks.native_curvature (ρ:=ρ') q3 q4 M0 bp r0 (by dsimp [ρ'];linarith) (by dsimp [ρ'];linarith)
  refine ⟨C,Cp.le,?_⟩
  filter_upwards [h] with n hn
  intro P j x str mom std gap xn band r τ u f
  have proof:=hn P j x (!str) xn band mom std gap
  cases str <;> exact proof

theorem central_population {p:ℕ} (pp:0<p) {q M κ K b ρ:ℝ} (q3:3≤q) (q4:q≤4) (M0:0≤M)
    (kp:0<κ) (Kp:0<K) (bp:0<b) (r0:0≤ρ) (r1:ρ<1):FixedRectangle.Central p q M κ K b ρ:=
  central_from_native pp q3 q4 M0 kp Kp bp r0 r1 (native_curvature_population _ q3 q4 M0 bp r0 r1)
end SelfNormalized.FixedDimension

namespace SelfNormalized.Manuscript
open Specification Experiments RowCoefficient

/-- The log-free fixed-dimensional assertion of Theorem 2.1, with arbitrary
signed mixed third moments, both endpoint conventions and every sample size. -/
theorem theorem_2_1_fixed (p:ℕ)(hp:0<p) {q M κ K b ρ rank:ℝ} (hq:3≤q)(q4:q≤4)(M0:0≤M)
    (kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(rp:0<rank):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      projectedGap P ⌈rank*(1+log n)⌉₊ b ρ→twoTermError P A n≤C/(n:ℝ)^((q-2)/2):=
  FixedRectangle.supremum_of_central p hp hq q4 M0 kp Kp rp (fun _ hk _=>FixedDimension.central_population hk hq q4 M0 kp Kp bp r0 r1)
end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.theorem_2_1_fixed
