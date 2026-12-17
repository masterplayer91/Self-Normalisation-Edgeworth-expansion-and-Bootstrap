import ManyPackedReference
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame)
set_option maxHeartbeats 800000
set_option maxRecDepth 1800

theorem fitted_anchor_in_class {p k}(F:Frame p k 4)(A:Mat p)(a B:ℝ)(K:Set (Entries p×ℝ))(inside:((A*A.transpose:Entries p),a)∈K)
    (bound:‖(packedScatter F (A*A.transpose),(0:ℝ),a)‖≤B):
    (packedScatter F (A*A.transpose),(0:ℝ),a)∈packedCoefficientClass F K B:=by
  refine ⟨mem_closedBall_zero_iff.mpr bound,?_⟩
  refine ⟨(A*A.transpose,a),inside,?_⟩
  unfold packedChart anchorChart
  rw [packed_anchor_gather]

theorem fit_scatter {p k}(F:Frame p k 4)(h:ℝ)(R:Entries p):
    qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h (packedScatter F R)=packedScatter F R:=by
  ext i;change (if PolynomialBandShift.deg (F.ex i)=1 then h else 1)*packedScatter F R i=_
  by_cases hi:i∈Set.range (quadSlot F)
  · obtain ⟨x,rfl⟩:=hi;have e:PolynomialBandShift.deg (F.ex (quadSlot F x))=2:=slot_degree ..
    rw [e];norm_num
  · have z:packedScatter F R i=0:=dif_neg hi
    rw [z,mul_zero]

theorem fitload_continuous {k:ℕ}(d:Fin k→ℕ):
    Continuous (fun s:ℝ×EV k=>qfitLoad d s.1 s.2):=by
  let f:=fun s:ℝ×EV k=>fun i:Fin k=>(if d i=1 then s.1 else 1)*s.2 i
  have co:Continuous f:=by apply continuous_pi;intro i;by_cases h:d i=1 <;> simp only [f,h,if_true,if_false] <;> fun_prop
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous).comp co

theorem real_lift_continuous {p k}(F:Frame p k 4)(x:Vec p):
    Continuous (fun t:ℝ=>physicalLift F t x):=by
  let f:=fun t:ℝ=>fun i:Fin k=>t^(PolynomialBandShift.deg (F.ex i)-1)*(t*(rawLift F x i))
  have co:Continuous f:=continuous_pi (fun i=>by unfold f;fun_prop)
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.continuous).comp co

theorem real_lift_zero {p k}(F:Frame p k 4)(x:Vec p):physicalLift F 0 x=0:=by
  unfold physicalLift;simp

theorem prows_zero {p k}(F:Frame p k 4)(R:Entries p)(x:Vec p)(b:Bool):packedUpperRow F R 0 x b=0:=by
  cases b <;> simp [packedUpperRow,real_lift_zero]

def packedBaseArg {p k}(F:Frame p k 4)(m:ℕ)(R:Entries p)(h a:ℝ)(y:Vec p):EV k×ℝ×ℝ:=
  let T:Entries p:=(1-m*h^2) • R
  let num:=fun i=>sqrt (T i i)*y i
  (h • lowPut F num+(1-m*h^2) • packedScatter F R,h,a)

theorem packed_zero_rows {p k m}(F:Frame p k 4)(R:Entries p)(h a:ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool)(y:Vec p):
    packedReferenceArg F R h a 0 x s b y=packedBaseArg F m R h a y:=by
  unfold packedReferenceArg manyPacked
  simp only [Pi.zero_apply,prows_zero,Finset.sum_const_zero,add_zero,map_add,map_smul,fitPut,fit_scatter]
  simp [packedBaseArg,manyAxes,uMark]
  rfl
theorem packed_base_zero {p k}(F:Frame p k 4)(m:ℕ)(R:Entries p)(a:ℝ)(y:Vec p):
    packedBaseArg F m R 0 a y=(packedScatter F R,(0:ℝ),a):=by simp [packedBaseArg]

theorem packed_base_continuous {p k}(F:Frame p k 4)(m:ℕ):
    Continuous (fun u:ℝ×((Entries p×ℝ)×Vec p)=>packedBaseArg F m u.2.1.1 u.1 u.2.1.2 u.2.2):=by
  have sc:= (packed_scatter_smooth F 1).continuous
  unfold packedBaseArg;dsimp only
  fun_prop

theorem packed_direction_continuous {p k m}(F:Frame p k 4)(R:Entries p)(h a:ℝ)(x s:Fin m→Vec p)(b:Fin m→Bool):
    Continuous (fun v:(Fin m→ℝ)×Vec p=>packedReferenceArg F R h a v.1 x s b v.2):=by
  let rr:=fun (i:Fin m)(t:ℝ)=>packedUpperRow F R t (x i) (b i)
  have co(i:Fin m):Continuous (rr i):=by
    unfold rr packedUpperRow
    cases b i <;> simp only [Bool.false_eq_true,if_true,if_false] <;> first | exact (highRest F).continuous.comp (real_lift_continuous F (x i)) | fun_prop
  let S:=fun w:(Fin m→ℝ)×Vec p=>manyAxes (h^2) R (fun l=>chosenRow R (x l) (s l) (b l)) w.1
  have ms:Continuous S:=by unfold S manyAxes;fun_prop
  have uv:Continuous (fun w:(Fin m→ℝ)×Vec p=>uMark (S w,w.2)):=by unfold uMark;fun_prop
  have ev:Continuous (fun w:(Fin m→ℝ)×Vec p=>manyPacked F R h w.1 x b (uMark (S w,w.2))):=by
    unfold manyPacked
    exact (((lowPut F).continuous.comp uv).add continuous_const).add
      (continuous_finset_sum _ (fun i _=>(co i).comp ((continuous_apply i).comp continuous_fst)))
  exact (((qfitLoad _ h).continuous.comp ev).prodMk continuous_const)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_direction_continuous
