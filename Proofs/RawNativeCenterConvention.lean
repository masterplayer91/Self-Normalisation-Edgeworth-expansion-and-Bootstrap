import NativeLowCoveragePrice
import FiniteRankCenter
open MeasureTheory Real Set Finset Filter Matrix
open scoped Topology BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalCube EmpiricalGaussian BootstrapInterpolation EmpiricalCalibration CubeTensorMoments

theorem coupled_single_convention {p}(R:Entries p)(A:Mat p)(D:PathDomain p→ℝ)(z:ℝ)(x:Vec p×Vec p):
    coupledSingle4 R A D z true x-coupledSingle4 R A D z false x=
      fourthRemainder D R 0 z x.1 (A.mulVec x.2):=by
  simp [coupledSingle4,coupledRow,fourthRemainder,lin]

theorem coupled_pair_convention {p}(R:Entries p)(A:Mat p)(D:PathDomain p→ℝ)(z:ℝ)(x y:Vec p×Vec p):
    fourDiff (coupledPair33 R A D z) x y=
      pairedRemainder D R 0 z x.1 y.1 (A.mulVec x.2) (A.mulVec y.2):=by
  simp [fourDiff,coupledPair33,coupledRow,pairedRemainder,bil]

theorem coupled_finite_center {p}(R:Entries p)(A:Mat p)(D:ℕ→PathDomain p→ℝ)
    (μ:Measure (Vec p×Vec p))(z t:ℝ):
    D 0 (((z,0),0),0)+z*(∫x,coupledSingle4 R A (D 1) z true x-coupledSingle4 R A (D 1) z false x ∂μ)+
      t*(∫w,fourDiff (coupledPair33 R A (D 2) z) w.1 w.2 ∂μ.prod μ)=
      finiteRankCenter D μ Prod.fst (fun x=>A.mulVec x.2) R z t:=by
  simp only [coupled_single_convention,coupled_pair_convention,finiteRankCenter]

/-- The exact binomial weights of the native interpolation, including the two
signed terms and the zero three-row target. Each available estimate is for
its actual weighted mode, so there is no division by a binomial coefficient. -/
theorem retained_center_triangle {p}(R:Entries p)(A:Mat p)(D:ℕ→PathDomain p→ℝ)
    (μ:Measure (Vec p×Vec p))(z t:ℝ)(s:ℕ→ℝ){b0 b1 b2 b3:ℝ}
    (e0:|s 0-D 0 (((z,0),0),0)|≤b0)
    (e1:|s 1-z*(∫x,coupledSingle4 R A (D 1) z true x-coupledSingle4 R A (D 1) z false x ∂μ)|≤b1)
    (e2:|s 2-t*(∫w,fourDiff (coupledPair33 R A (D 2) z) w.1 w.2 ∂μ.prod μ)|≤b2)
    (e3:|s 3|≤b3):
    |(∑j∈range 4,s j)-finiteRankCenter D μ Prod.fst (fun x=>A.mulVec x.2) R z t|≤b0+b1+b2+b3:=by
  rw [←coupled_finite_center]
  have split:(∑j∈range 4,s j)=s 0+s 1+s 2+s 3:=by simp [Finset.sum_range_succ]
  rw [split]
  let y:=z*(∫x,coupledSingle4 R A (D 1) z true x-coupledSingle4 R A (D 1) z false x ∂μ)
  let v:=t*(∫w,fourDiff (coupledPair33 R A (D 2) z) w.1 w.2 ∂μ.prod μ)
  let m:=D 0 (((z,0),0),0)
  change |s 0+s 1+s 2+s 3-(m+y+v)|≤_
  rw [show s 0+s 1+s 2+s 3-(m+y+v)=(s 0-m+(s 1-y)+(s 2-v))+s 3 by ring]
  exact (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add e0 e1)) e2)) e3)

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.retained_center_triangle
