import ProjectionAction
import PopulationAssembly
import CoordinateProjection
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset CutProjection PopulationAssembly
open scoped BigOperators Matrix

def selectArray {p n k}(e:Fin k↪Fin p)(s:Vec k)(x:Rows n p):Rows n k:=fun j=>selectOriented e s (x j)

theorem sampleProjection {p n k}(P:RowLaw p)(e:Fin k↪Fin p)(s:Vec k):
    MeasurePreserving (selectArray e s) (rowArray n P) (rowArray n (lowerLaw P e s)):=by
  apply measurePreserving_pi;intro j;exact ⟨measurableOriented _ _,rfl⟩

def selectedLoad {p k}(e:Fin k↪Fin p)(c:Vec k)(i:Fin k)(j:Fin p):ℝ:=if j=e i then c i else 0

theorem selectedNum {p n k}(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)(J:Finset (Fin p))(inJ:∀i,e i∈J)
    (τ:ℝ)(i:Fin k)(x:Rows n p):
    loadedNum J (selectedLoad e (fun j=>(sqrt n)⁻¹*s j)) τ i x=iidTotal τ (.inl i) (selectArray e s x):=by
  have t (r:Fin n):cutVec τ (selectArray e s x r) i=s i*(cutVec τ (x r) (e i)):=congrFun (cutMapped e s hs (x r) τ) i
  dsimp only [cutVec] at t
  simp only [iidTotal,degree,Sum.elim_inl,feature,t,loadedNum,realLinear,selectedLoad,ite_mul,zero_mul,Finset.sum_ite_eq',inJ,if_true,pow_one,Finset.mul_sum,cutVec,t]
  apply Finset.sum_congr rfl;intro j _;ring

theorem selectedScatter {p n k}(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)(J:Finset (Fin p))(inJ:∀i,e i∈J)
    (τ:ℝ)(i:Fin k)(x:Rows n p):
    loadedSc J (selectedLoad e (fun _=>(sqrt n)⁻¹^2)) τ i x=iidTotal τ (.inr i) (selectArray e s x):=by
  have t (r:Fin n):cutVec τ (selectArray e s x r) i=s i*(cutVec τ (x r) (e i)):=congrFun (cutMapped e s hs (x r) τ) i
  dsimp only [cutVec] at t
  simp only [iidTotal,degree,Sum.elim_inr,feature,t,mul_pow,show s i^2=1 by simpa [pow_two] using hs i,one_mul,
    loadedSc,realMarkTotal,realSquares,selectedLoad,ite_mul,zero_mul,Finset.sum_ite_eq',inJ,if_true,Finset.mul_sum,cutVec,t]

theorem selectedCov {p k}(P:RowLaw p)(e:Fin k↪Fin p)(s:Vec k)(J:Finset (Fin p))(inJ:∀i,e i∈J)(n:ℕ):
    loadedCovariance P J (selectedLoad e (fun j=>(sqrt n)⁻¹*s j)) n=iidCov (lowerLaw P e s) n:=by
  funext i j
  simp only [loadedCovariance,selectedLoad,ite_mul,mul_ite,zero_mul,mul_zero,Finset.sum_ite_eq',inJ,if_true,
    Finset.sum_ite_irrel,Finset.sum_const_zero,iidCov,correlLower];ring

private theorem iidMeas {p n}(τ:ℝ)(j:Slot p):Measurable (iidTotal (n:=n) τ j):=by
  have mc:Measurable (cutVec (p:=p) τ):=by
    apply measurable_pi_lambda;intro i
    exact (measurable_id.piecewise (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const).comp (measurable_pi_apply i)
  have mf:Measurable (fun x:Vec p=>feature x j):=by cases j <;> simp [feature] <;> fun_prop
  exact measurable_const.mul (Finset.measurable_sum _ (fun r _=>mf.comp (mc.comp (measurable_pi_apply r))))

/-- Literal equality of every coefficient and word of the two physical lists,
computed either in the full experiment with signed sparse loads or after
projection. No replacement of the ambient cutoff by a dimensional surrogate. -/
theorem physicalSelectedWords {p k}(P:RowLaw p)(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)
    (J:Finset (Fin p))(inJ:∀i,e i∈J)(n m:ℕ)(τ:ℝ):
    loadedMomentTerms P J (selectedLoad e (fun j=>(sqrt n)⁻¹*s j)) (selectedLoad e (fun _=>(sqrt n)⁻¹^2)) n m τ=
      iidMomentTerms (lowerLaw P e s) τ n m:=by
  let Q:=lowerLaw P e s
  let U:Fin k→Rows n k→ℝ :=fun i=>iidTotal τ (.inl i)
  let V:Fin k→Rows n k→ℝ :=fun i=>iidTotal τ (.inr i)
  let W:=squareData V (iidCov Q n)
  let L:=selectArray (n:=n) e s
  have hU:∀i,Measurable (U i):=fun i=>iidMeas _ _
  have hW:∀i,Measurable (W i):=by intro i;cases i with | inl i=>exact iidMeas _ _ | inr j=>exact measurable_const
  have selU:loadedNum (n:=n) J (selectedLoad e (fun j=>(sqrt n)⁻¹*s j)) τ=fun i x=>U i (L x):=
    funext fun i=>funext (selectedNum e s hs J inJ τ i)
  have selW:squareData (loadedSc (n:=n) J (selectedLoad e (fun _=>(sqrt n)⁻¹^2)) τ) (iidCov Q n)=fun i x=>W i (L x):=by
    funext i x;cases i with | inl i=>exact selectedScatter e s hs J inJ τ i x | inr i=>rfl
  unfold loadedMomentTerms iidMomentTerms sampleProjectedTerms literalTerms
  rw [selectedCov P e s J inJ n,selU,selW]
  congr 1;funext idx
  unfold sampleArrayCoef
  let f:Rows n k→ℝ:=fun x=>powerWeight U idx.2.2.1 x*powerWeight W idx.2.2.2 x
  have mf:Measurable f:=(powerWeight_meas U hU _).mul (powerWeight_meas W hW _)
  have mp:=sampleProjection (n:=n) P e s
  have hi:=integral_map (μ:=rowArray n P) mp.measurable.aemeasurable mf.aestronglyMeasurable
  rw [mp.map_eq] at hi
  exact congrArg (fun c:ℝ=> c / _ / _) hi.symm

theorem capCommutes {p k n}(e:Fin k↪Fin p)(s:Vec k)(hs:∀i,s i*s i=1)(τ:ℝ)(cap:ℝ→ℝ)(x:Rows n p):
    selectOriented e s (modifiedStatistic τ cap x)=modifiedStatistic τ cap (selectArray e s x):=by
  funext i
  have t (r:Fin n):cutVec τ (selectArray e s x r) i=s i*(cutVec τ (x r) (e i)):=congrFun (cutMapped e s hs (x r) τ) i
  dsimp only [selectOriented,modifiedStatistic]
  simp only [t,mul_pow,show s i^2=1 by simpa [pow_two] using hs i,one_mul,←Finset.mul_sum];ring

end SelfNormalized.RowCoefficient
