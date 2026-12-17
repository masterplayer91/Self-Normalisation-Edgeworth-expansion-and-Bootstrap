import ActualTableRadius
import PopulationInterpretation
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification Manuscript

def scaleArray {n p}(a:Vec p)(x:Rows n p):Rows n p:=fun i=>coordinateScale a (x i)

theorem scaled_selected {n p}(a:Vec p)(x:Rows n p)(v:Fin n→Fin n):
    selected (scaleArray a x) v=scaleArray a (selected x v):=by
  funext i j;dsimp [selected,centered,scaleArray,coordinateScale];rw [←Finset.mul_sum];ring

theorem scaled_maximum {n p}[NeZero p](a:Vec p)(ap:∀i,0<a i)(s:Target)(x:Rows n p):
    maximum s (scaleArray a x)=maximum s x:=by
  have h(j):component (scaleArray a x) j=component x j:=component_scale x a ap j
  unfold maximum;simp only [h]

theorem scaled_cutoff {n p}[NeZero n][NeZero p](a:Vec p)(ap:∀i,0<a i)(s:Target)(x:Rows n p)(b:ℝ):
    cutoff empirical s (scaleArray a x) b=cutoff empirical s x b:=by
  classical
  unfold cutoff;congr 1
  ext t;congr 1
  change b≤EmpiricalCalibration.freq (fun i=>maximum s (selected (scaleArray a x) i)≤t) ↔ b≤EmpiricalCalibration.freq (fun i=>maximum s (selected x i)≤t)
  simp_rw [scaled_selected,scaled_maximum a ap]

theorem ordinary_coverage_scale {n p}[NeZero n][NeZero p](P:RowLaw p)(a:Vec p)(ap:∀i,0<a i)
    (s:Target){b:ℝ}(bp:0<b)(bu:b≤1):
    coverage (scaledRows P a) (empiricalSingle (n:=n) s) b=coverage P (empiricalSingle (n:=n) s) b:=by
  have preserve:MeasurePreserving (scaleArray (n:=n) a) (Measure.pi fun _:Fin n=>(P:Measure (Vec p)))
      (Measure.pi fun _:Fin n=>(scaledRows P a:Measure (Vec p))):=by
    apply measurePreserving_pi;intro i
    exact ⟨measurable_pi_lambda _ (fun j=>measurable_const.mul (measurable_pi_apply j)),rfl⟩
  let T: Set (Rows n p):={x|empiricalSingle s x b}
  have mt:MeasurableSet T:=EmpiricalRankEvents.ordinary_measurable s bp bu
  have e:scaleArray a ⁻¹' T=T:=by
    ext x;change maximum s (scaleArray a x)≤cutoff empirical s (scaleArray a x) b↔maximum s x≤cutoff empirical s x b
    rw [scaled_maximum a ap,scaled_cutoff a ap]
  change (Measure.pi fun _:Fin n=>(scaledRows P a:Measure (Vec p))).real T=_
  rw [←preserve.measureReal_preimage mt.nullMeasurableSet,e];rfl
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.ordinary_coverage_scale
