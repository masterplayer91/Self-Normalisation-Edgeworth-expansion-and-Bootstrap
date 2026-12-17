import OperatorFitRegions
import CoreCoordinates
open MeasureTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open EmpiricalReservoir PolynomialBandShift EmpiricalOrdinary
def degreeCLM {p k d:ℕ}(F:Frame p k d)(h:ℝ):EV k→L[ℝ](EV k):=
  let D:EV k→ₗ[ℝ] EV k:={
    toFun:=diag (fun j=>h^(deg (F.ex j)-2))
    map_add':=by intro x y;ext j;change _*(x j+y j)=_*x j+_*y j;ring
    map_smul':=by intro c x;ext j;change _*(c*x j)=c*(_*x j);ring}
  D.toContinuousLinearMap

theorem degreeCLM_bound {p k d:ℕ}(F:Frame p k d){h:ℝ}(h0:0≤h)(h1:h≤1):‖degreeCLM F h‖≤1:=by
  apply (degreeCLM F h).opNorm_le_bound zero_le_one;intro x
  have hi(j:Fin k):|h^(deg (F.ex j)-2)|≤1:=by rw [abs_of_nonneg (pow_nonneg h0 _)];exact pow_le_one₀ h0 h1
  exact (coord_equivNorm (fun j=>h^(deg (F.ex j)-2)) (l:=0) (by norm_num) (fun _=>abs_nonneg _) hi x).2

/-- Actual normalized first through fourth fit coordinates. The leading first
coordinate in a maximum stays unmodified; only the inputs of its fitted cutoff
are being written here. -/
theorem physical_mark_scale {p k d:ℕ}(F:Frame p k d)(h:ℝ){I:Type}[Fintype I](Y:I→EV k)(j:Fin k):
    (h • degreeCLM F h (h • ∑i,Y i)) j=h^(max 2 (deg (F.ex j)))*(∑i,(Y i) j):=by
  have ex:2+(deg (F.ex j)-2)=max 2 (deg (F.ex j)):=by omega
  change h*(h^(deg (F.ex j)-2)*(h*(∑i,Y i) j))=_
  rw [←ex,pow_add]
  have pt:(∑i,Y i) j=∑i,(Y i) j:=by
    let L:=EuclideanSpace.proj j (𝕜:=ℝ)
    exact map_sum L _ _
  rw [pt];ring
end SelfNormalized.EmpiricalOrdinary.AnyBand
