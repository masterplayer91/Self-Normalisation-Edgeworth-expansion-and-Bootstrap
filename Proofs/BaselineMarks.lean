import FiniteGaussianKernel
import BaselineOmission
open Real Filter Set MeasureTheory Metric Function Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

def bareAxes {p:ℕ}(R:Entries p)(z:ℝ):Axes p:=(z,R,0,0)
def rootU {p:ℕ}(R:Entries p)(y:Vec p)(i:Fin p):ℝ:=sqrt (R i i)*y i
def bare3 {p:ℕ}(R:Entries p)(z:ℝ)(y:Vec p):Tensor p 3:=fun j=>
  let u:=rootU R y;
  -(u (j 0)*R (j 1) (j 2)+u (j 1)*R (j 0) (j 2)+u (j 2)*R (j 0) (j 1))+
    2*z*u (j 0)*u (j 1)*u (j 2)
def bare4 {p:ℕ}(R:Entries p)(z:ℝ)(y:Vec p):Tensor p 4:=fun j=>
  let u:=rootU R y;let i:=j 0;let a:=j 1;let b:=j 2;let c:=j 3
  u i*u a*R b c+u i*u b*R a c+u i*u c*R a b+u a*u b*R i c+u a*u c*R i b+u b*u c*R i a-
    3*z*u i*u a*u b*u c

theorem bare_factor {p:ℕ}(R:Entries p)(z:ℝ)(y:Vec p):
    cubicMark (bareAxes R z,y)=z • bare3 R z y ∧ quarticMark (bareAxes R z,y)=z^2 • bare4 R z y:=by
  constructor
  · funext j;simp [cubicMark,bareAxes,bare3,uMark,rootU];ring
  · funext j;simp [quarticMark,bareAxes,bare4,uMark,rootU];ring

def bareLevel {p:ℕ}(R:Entries p)(a:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (w:((ℝ×ℝ)×ℝ)×Vec p):Entries p×ℝ:=
  let z:=w.1.1.1;let S:=covMark (bareAxes R z,w.2)
  (S,a+w.1.1.2*k0 S+w.1.2*(lin (k S) (bare4 R z w.2)+CubeTensorMoments.bil (g S) (bare3 R z w.2) (bare3 R z w.2)))

theorem bare_diagonal {p:ℕ}(R:Entries p)(a:ℝ)(k0:Entries p→ℝ)(k:Fourth p)(g:Paired p)(z:ℝ)(y:Vec p):
    (bareLevel R a k0 k g (((z,z),z^2),y)).2=a+levelOffset k0 k g (bareAxes R z,y):=by
  have b:=bare_factor R z y
  let S:=covMark (bareAxes R z,y)
  have l:lin (k S) (z^2 • bare4 R z y)=z^2*lin (k S) (bare4 R z y):=by
    unfold lin;rw [mul_sum];apply sum_congr rfl;intro i _;simp;ring
  have v:CubeTensorMoments.bil (g S) (z • bare3 R z y) (z • bare3 R z y)=z^2*CubeTensorMoments.bil (g S) (bare3 R z y) (bare3 R z y):=by
    unfold CubeTensorMoments.bil;rw [mul_sum];apply sum_congr rfl;intro i _;rw [mul_sum];apply sum_congr rfl;intro j _;simp;ring
  unfold bareLevel levelOffset
  dsimp only
  rw [b.1,b.2,l,v];change a+z*k0 S+z^2*_=a+(z*k0 S+_+_);ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.bare_diagonal
