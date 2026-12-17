import GaussianMarkedPacking
import ThirdDefectParity
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame)
set_option maxHeartbeats 600000
set_option maxRecDepth 1800

def manyPacked {p k m}(F:Frame p k 4)(R:Entries p)(h:ℝ)(u:Fin m→ℝ)(x:Fin m→Vec p)(b:Fin m→Bool)(num:Vec p):EV k:=
  lowPut F num+(1-m*h^2) • packedScatter F R+∑l,packedUpperRow F R (u l) (x l) (b l)

theorem many_packed_gather {p k m}(F:Frame p k 4)(A:Mat p)(h:ℝ)(u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)(num:Vec p):
    let R:Entries p:=A*A.transpose
    let v:=fun l=>chosenRow R (x l) (s l) (b l)
    let a:=manyAxes (h^2) R v u
    let z:=manyPacked F R h u x b num
    gatherData F (qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h z)=(h • num,a.2):=by
  intro R v a z
  have atIndex(i:Fin k):z i=lowPut F num i+(1-m*h^2)*packedScatter F R i+∑l,packedUpperRow F R (u l) (x l) (b l) i:=by
    change _+((EuclideanSpace.proj (𝕜:=ℝ) i) (∑l,packedUpperRow F R (u l) (x l) (b l)))=_
    rw [map_sum];rfl
  have low(i:Fin p):z (packedLin F i)=num i:=by
    have n:=congrFun (lowGet_put F num) i
    change lowPut F num (packedLin F i)=num i at n
    rw [atIndex,n,show packedScatter F R (packedLin F i)=0 from congrFun (packed_scatter_low F R) i]
    simp [prows_low]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    change qfitLoad _ h z (packedLin F i)=h*num i
    rw [packedLin,(packed_scaled_slot F (by decide:0<1) (by decide) _ h z).2]
    simpa only [if_true] using congrArg (h*·) (low i)
  · funext i j
    change qfitLoad _ h z (packedSlot F (by decide:0<2) (by decide) ![i,j])=_
    rw [(packed_scaled_slot F (by decide:0<2) (by decide) ![i,j] h z).2]
    change (if (2:ℕ)=1 then h else 1)*z (quadSlot F (i,j))=_
    rw [atIndex]
    have lo:lowPut F num (quadSlot F (i,j))=0:=put_high_zero F (by decide:0<2) (by decide) (by decide) ![i,j] num
    rw [lo,packed_scatter_quad];simp only [R,prows_quad]
    simp [a,manyAxes,v,chosenRow,Finset.sum_apply,R]
  · funext l
    change qfitLoad _ h z (packedSlot F (by decide:0<3) (by decide) l)=_
    rw [(packed_scaled_slot F (by decide:0<3) (by decide) l h z).2,atIndex,
      packed_scatter_other _ _ _ _ (by decide),put_high_zero _ _ _ (by decide)]
    simp only [prows_high _ _ _ _ _ (by decide:0<3) (by decide) (by decide) (by decide)]
    simp [a,manyAxes,v,chosenRow,Finset.sum_apply]
  · funext l
    change qfitLoad _ h z (packedSlot F (by decide:0<4) (by decide) l)=_
    rw [(packed_scaled_slot F (by decide:0<4) (by decide) l h z).2,atIndex,
      packed_scatter_other _ _ _ _ (by decide),put_high_zero _ _ _ (by decide)]
    simp only [prows_high _ _ _ _ _ (by decide:0<4) (by decide) (by decide) (by decide)]
    simp [a,manyAxes,v,chosenRow,Finset.sum_apply]

/-- The fitted argument in packed Fourier coordinates after changing the
residual Gaussian numerator to the normalized testing coordinate y. -/
def packedReferenceArg {p k m}(F:Frame p k 4)(R:Entries p)(h a:ℝ)(u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)(y:Vec p):EV k×ℝ×ℝ:=
  let m₀:=manyAxes (h^2) R (fun l=>chosenRow R (x l) (s l) (b l)) u
  let z:=manyPacked F R h u x b (uMark (m₀,y))
  (qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h z,h,a)

theorem packed_reference_chart {p k m}(F:Frame p k 4)(A:Mat p)(h a:ℝ)(u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)(y:Vec p):
    let R:Entries p:=A*A.transpose
    let m₀:=manyAxes (h^2) R (fun l=>chosenRow R (x l) (s l) (b l)) u
    packedChart F (packedReferenceArg F R h a u x s b y)=gaussianChart h a m₀ y:=by
  intro R m₀
  exact congrArg (fun d:QuarticData p=>((d,h),a)) (many_packed_gather F A h u x s b (uMark (m₀,y)))

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_reference_chart
