import PackedGaussianAnchor
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame features)
set_option maxRecDepth 1400
set_option maxHeartbeats 500000

theorem lift_slot {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(l:Fin m→Fin p)(t:ℝ)(x:Vec p):
    physicalLift F t x (packedSlot F mp mb l)=t^m*mark m x l:=by
  rw [physicalLift,(packed_scaled_slot F mp mb l t _).1]
  change t^(m-1)*(t*features F (packedSlot F mp mb l) x)=_
  rw [packed_feature,←mul_assoc,←pow_succ,show m-1+1=m by omega];rfl

theorem slot_not_low {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(off:m≠1)(l:Fin m→Fin p):
    packedSlot F mp mb l ∉Set.range (packedLin F):=by
  rintro ⟨i,eq⟩
  have h:=congrArg (fun i=>PolynomialBandShift.deg (F.ex i)) eq
  exact off ((slot_degree F mp mb l).symm.trans (h.symm.trans (slot_degree F (by decide:0<1) (by decide) _)))
theorem put_high_zero {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(off:m≠1)(l:Fin m→Fin p)(x:Vec p):
    lowPut F x (packedSlot F mp mb l)=0:=by
  have nr:=slot_not_low F mp mb off l
  rw [lowPut_at]
  apply sum_eq_zero;intro i _
  exact if_neg (fun e=>nr ⟨i,e.symm⟩)

/-- Only the numerator of a reference row is random. Its raw scatter is
the entire covariance, and the third and fourth marks vanish. -/
def packedUpperRow {p k}(F:Frame p k 4)(R:Entries p)(t:ℝ)(x:Vec p)(b:Bool):EV k:=
  if b then highRest F (physicalLift F t x) else t^2 • packedScatter F R
theorem prows_low {p k}(F:Frame p k 4)(R:Entries p)(t:ℝ)(x:Vec p)(b:Bool)(i:Fin p):
    packedUpperRow F R t x b (packedLin F i)=0:=by
  cases b
  · change t^2 * packedScatter F R (packedLin F i)=0
    rw [show packedScatter F R (packedLin F i)=0 from congrFun (packed_scatter_low F R) i,mul_zero]
  · change (if packedLin F i∈Set.range (packedLin F) then (0:ℝ) else 1)*_=0
    rw [if_pos ⟨i,rfl⟩,zero_mul]
theorem prows_quad {p k}(F:Frame p k 4)(A:Mat p)(t:ℝ)(x:Vec p)(b:Bool)(i j:Fin p):
    packedUpperRow F (A*A.transpose) t x b (quadSlot F (i,j))=t^2*(lowerScatter (A*A.transpose) x b) i j:=by
  cases b
  · change t^2*packedScatter F (A*A.transpose) (quadSlot F (i,j))=_
    rw [packed_scatter_quad];rfl
  · change (if quadSlot F (i,j)∈Set.range (packedLin F) then (0:ℝ) else 1)*_=_
    have fail:quadSlot F (i,j)∉Set.range (packedLin F):=slot_not_low F (by decide:0<2) (by decide) (by decide) ![i,j]
    rw [if_neg fail,one_mul]
    simpa [quadSlot,mark,Fin.prod_univ_two,lowerScatter] using lift_slot F (by decide:0<2) (by decide) ![i,j] t x
theorem prows_high {p k m}(F:Frame p k 4)(R:Entries p)(t:ℝ)(x:Vec p)(b:Bool)
    (mp:0<m)(mb:m≤4)(off:m≠1)(nq:m≠2)(l:Fin m→Fin p):
    packedUpperRow F R t x b (packedSlot F mp mb l)=t^m*upperMark m x b l:=by
  cases b
  · change t^2 * packedScatter F R (packedSlot F mp mb l)=_
    simp [packed_scatter_other F R mp mb nq l,upperMark]
  · change (if packedSlot F mp mb l∈Set.range (packedLin F) then (0:ℝ) else 1)*_=_
    rw [if_neg (slot_not_low F mp mb off l),one_mul];exact lift_slot F mp mb l t x

def markedInput {p k}(F:Frame p k 4)(R:Entries p)(j h:ℝ)(u:RowPlane)(x y:Vec p)(b d:Bool)(num:Vec p):EV k:=
  lowPut F num+(1-j*h^2) • packedScatter F R+packedUpperRow F R u.1 x b+packedUpperRow F R u.2 y d

theorem marked_input_gather {p k}(F:Frame p k 4)(A:Mat p)(j h:ℝ)(u:RowPlane)(x y s t:Vec p)(b d:Bool)(num:Vec p):
    let R:Entries p:=A*A.transpose
    let v:PairRow p:=(chosenRow R x s b,chosenRow R y t d)
    let m:=totalMark j R (((h^2,v),u.1),u.2)
    let arg:=markedInput F R j h u x y b d num
    gatherData F (qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h arg)=(h • num,m.2):=by
  intro R v m arg
  have low(i:Fin p):arg (packedLin F i)=num i:=by
    have n:=congrFun (lowGet_put F num) i
    change lowPut F num (packedLin F i)=num i at n
    dsimp only [arg,markedInput,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [prows_low,prows_low,show packedScatter F R (packedLin F i)=0 from congrFun (packed_scatter_low F R) i,n];ring
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i
    change qfitLoad _ h arg (packedLin F i)=h*num i
    rw [packedLin,(packed_scaled_slot F (by decide:0<1) (by decide) _ h arg).2]
    simpa only [if_true] using congrArg (h*·) (low i)
  · funext i l
    change qfitLoad _ h arg (packedSlot F (by decide:0<2) (by decide) ![i,l])=_
    rw [(packed_scaled_slot F (by decide:0<2) (by decide) ![i,l] h arg).2]
    change (if (2:ℕ)=1 then h else 1)*arg (quadSlot F (i,l))=_
    dsimp only [arg,markedInput,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [prows_quad,prows_quad,packed_scatter_quad]
    rw [show lowPut F num (quadSlot F (i,l))=0 from put_high_zero F (by decide:0<2) (by decide) (by decide) _ num]
    simp [m,totalMark,v,chosenRow,remainderScale,firstRow,secondRow,R]
  · funext l
    change qfitLoad _ h arg (packedSlot F (by decide:0<3) (by decide) l)=_
    rw [(packed_scaled_slot F (by decide:0<3) (by decide) l h arg).2]
    dsimp only [arg,markedInput,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [prows_high _ _ _ _ _ _ _ (by decide) (by decide),prows_high _ _ _ _ _ _ _ (by decide) (by decide),
      put_high_zero _ _ _ (by decide),packed_scatter_other _ _ _ _ (by decide)]
    simp [m,totalMark,v,chosenRow,remainderScale,firstRow,secondRow]
  · funext l
    change qfitLoad _ h arg (packedSlot F (by decide:0<4) (by decide) l)=_
    rw [(packed_scaled_slot F (by decide:0<4) (by decide) l h arg).2]
    dsimp only [arg,markedInput,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [prows_high _ _ _ _ _ _ _ (by decide) (by decide),prows_high _ _ _ _ _ _ _ (by decide) (by decide),
      put_high_zero _ _ _ (by decide),packed_scatter_other _ _ _ _ (by decide)]
    simp [m,totalMark,v,chosenRow,remainderScale,firstRow,secondRow]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.marked_input_gather
