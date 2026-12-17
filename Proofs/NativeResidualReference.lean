import ResidualGaussianKernel
import PackedGaussianMajority
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference ProjectedSandwich BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

def packedBranch {p k}(F:Frame p k 4)(R:Entries p)(t:ℝ)(x s:Vec p)(b:Bool):EV k:=
  if b then physicalLift F t x else lowPut F (t • s)+t^2 • packedScatter F R

theorem packed_branch_partition {p k}(F:Frame p k 4)(R:Entries p)(t:ℝ)(x s:Vec p)(b:Bool):
    packedBranch F R t x s b=
      lowPut F (t • (chosenRow R x s b).1)+packedUpperRow F R t x b:=by
  cases b
  · rfl
  · change physicalLift F t x=lowPut F (t • x)+highRest F (physicalLift F t x)
    have low:lowGet F (physicalLift F t x)=t • x:=by
      funext i;change physicalLift F t x (packedLin F i)=t*x i
      rw [packedLin,lift_slot];simp [mark]
    rw [←low,split_packed]

theorem native_packed_sum {p k m:ℕ}(F:Frame p k 4)(R:Entries p)(h:ℝ)(u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)
    (sv:ℝ)(w:Vec p):
    (∑l,packedBranch F R (u l) (x l) (s l) (b l))+
        (lowPut F (sv • w)+(1-(m:ℝ)*h^2) • packedScatter F R)=
      manyPacked F R h u x b (retainedNum (fun l=>chosenRow R (x l) (s l) (b l)) u sv w):=by
  let v:=fun l=>chosenRow R (x l) (s l) (b l)
  have split:retainedNum v u sv w=sv • w+∑l,u l • (v l).1:=by
    funext i;simp [retainedNum,Finset.sum_apply]
  simp_rw [packed_branch_partition]
  rw [Finset.sum_add_distrib,manyPacked,split,map_add,map_sum]
  abel

theorem native_packed_low {p k m:ℕ}(F:Frame p k 4)(R:Entries p)(h:ℝ)(u:Fin m→ℝ)(x:Fin m→Vec p)(b:Fin m→Bool)(num:Vec p):
    lowGet F (manyPacked F R h u x b num)=num:=by
  have e(l:Fin m):lowGet F (packedUpperRow F R (u l) (x l) (b l))=0:=by
    funext i;exact prows_low ..
  rw [manyPacked,map_add,map_add,map_smul,map_sum,lowGet_put,packed_scatter_low]
  simp [e]

/-- The native translated Gaussian probability is exactly the physical
Gaussian integral after standardizing the coordinates, also for unbounded
retained marks and arbitrary measurable thresholds. -/
theorem native_residual_kernel {p k m:ℕ}(F:Frame p k 4)(A H:Mat p)(iv:H*(A*A.transpose)=1)(h a:ℝ)(om:0<1-(m:ℝ)*h^2)
    (W:EV k×ℝ×ℝ→Vec p)(wm:Measurable W)(u:Fin m→ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)
    (pos:∀i,0<(manyAxes (h^2) (A*A.transpose) (fun l=>chosenRow (A*A.transpose) (x l) (s l) (b l)) u).2.1 i i):
    let R:Entries p:=A*A.transpose
    let v:=fun l=>chosenRow R (x l) (s l) (b l)
    let S:=manyAxes (h^2) R v u
    let U:=positiveCube (faceCoordinates F) (widthOnState F W h (h,a))
    (factorLaw A).real {w| (∑l,packedBranch F R (u l) (x l) (s l) (b l))+
       (lowPut F (sqrt (1-(m:ℝ)*h^2) • w)+(1-(m:ℝ)*h^2) • packedScatter F R)∈U}=
    ∫y in {y:Vec p|∀i,|uMark (S,y) i|≤W (packedReferenceArg F R h a u x s b y) i},
      gaussianKernel (manyPrecision (m:=m) (h^2) H S) (manyMean S v u) y:=by
  intro R v S U
  let sv:=sqrt (1-(m:ℝ)*h^2)
  let yy:=fun w:Vec p=>fun i=>retainedNum v u sv w i/sqrt (S.2.1 i i)
  let Z: Set (Vec p):={y|∀i,|uMark (S,y) i|≤W (packedReferenceArg F R h a u x s b y) i}
  have ms:MeasurableSet Z:=by
    apply positive_cube_measurable (fun y=>uMark (S,y)) (fun y=>W (packedReferenceArg F R h a u x s b y))
    · unfold uMark;fun_prop
    · exact wm.comp ((packed_direction_continuous F R h a x s b).comp (continuous_const.prodMk continuous_id)).measurable
  have id(w:Vec p):uMark (S,yy w)=retainedNum v u sv w:=by
    funext i
    change sqrt (S.2.1 i i)*(retainedNum v u sv w i/sqrt (S.2.1 i i))=_
    have nz:sqrt (S.2.1 i i)≠0:=(sqrt_pos.2 (pos i)).ne'
    rw [mul_div_cancel₀ _ nz]
  have seteq: {w| (∑l,packedBranch F R (u l) (x l) (s l) (b l))+
       (lowPut F (sv • w)+(1-(m:ℝ)*h^2) • packedScatter F R)∈U}=yy ⁻¹' Z:=by
    ext w;change _∈U ↔ ∀i,|uMark (S,yy w) i|≤W (packedReferenceArg F R h a u x s b (yy w)) i
    rw [native_packed_sum]
    let N:=retainedNum v u sv w
    let z:=manyPacked F R h u x b N
    have ra:packedReferenceArg F R h a u x s b (yy w)=(qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h z,h,a):=by
      change (qfitLoad _ h (manyPacked F R h u x b (uMark (S,yy w))),h,a)=_
      rw [id]
    rw [id,ra]
    change (∀i,|faceCoordinates F z i|≤_) ↔ _
    rw [←get_eq,native_packed_low]
    rfl
  rw [seteq];exact residual_gaussian_formula A H iv (h^2) om S pos v u Z ms
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_residual_kernel
