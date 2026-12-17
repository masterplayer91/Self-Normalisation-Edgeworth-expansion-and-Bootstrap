import GaussianMarkChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalCalibration
open GaussianOrthant (bil covariance_precision_bounds)

def criticalMark {p:ℕ}(w:List (Fin p))(s:Entries p×ℝ):ℝ:=
  jetMark (shiftedEvent (lowerShape p)) w (CubeDensityChart.invEntries (CubeDensityChart.corrEntries s.1),fun _=>upperScatterRadius s)
def fittedDensity {p:ℕ}(s:Entries p×ℝ):ℝ:=-∑i,criticalMark [i] s

theorem mark_smooth_law {p:ℕ}(r:ℕ)(A:M (p+1))(S:Entries (p+1))(d:∀i,0<S i i)
    (g:gram A=Matrix.of (CubeDensityChart.corrEntries S)){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))(w:List (Fin (p+1))):
    ContDiffAt ℝ r (criticalMark w) (S,a) ∧ criticalMark w (S,a)=ddWord (factorBox A (fun _=>Iic (critical A false a))) w 0:=by
  let R:=gram A;let J:=R⁻¹;let z:=critical A false a
  obtain ⟨iv,_,lo,_⟩:=covariance_precision_bounds R (sym_gram A) kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have det:R.det≠0:=by
    have q:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_one] at q
    intro e;rw [e,mul_zero] at q;exact zero_ne_one q
  let F:=fun s:Entries (p+1)×ℝ=>(CubeDensityChart.invEntries (CubeDensityChart.corrEntries s.1),(fun _:Fin (p+1)=>upperScatterRadius s))
  have zq:=scatterRadius_smooth (r+1) (by omega) A S d g kp Kp sp ep eu ha
  have j0:CubeDensityChart.invEntries (CubeDensityChart.corrEntries S)=J:=by dsimp [J,R,CubeDensityChart.invEntries];rw [g]
  have eq:F (S,a)=(J,fun _=>z):=by ext <;> first | exact congrFun (congrFun j0 _) _ | exact zq.2
  rw [show R=Matrix.of (CubeDensityChart.corrEntries S) from g] at det
  have sf:ContDiffAt ℝ r F (S,a):=
    (((CubeDensityChart.inv_smooth r det).comp S (CubeDensityChart.corr_smooth r d)).comp (S,a) contDiffAt_fst).prodMk
      (contDiffAt_pi.mpr (fun _=>zq.1.of_le (by simp)))
  have marks:=true_spatial_marks A kp Kp sp z w 0 r
  dsimp only at marks
  simp only [Pi.zero_apply,sub_zero] at marks
  have mF:ContDiffAt ℝ r (jetMark (shiftedEvent (lowerShape (p+1))) w) (F (S,a)):=eq ▸ marks.1
  refine ⟨mF.comp _ sf,?_⟩
  change jetMark _ w (F (S,a))=_;rw [eq];exact marks.2

theorem density_smooth_law {p:ℕ}(r:ℕ)(A:M (p+1))(S:Entries (p+1))(d:∀i,0<S i i)
    (g:gram A=Matrix.of (CubeDensityChart.corrEntries S)){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)
    (ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    ContDiffAt ℝ r (fittedDensity (p:=p+1)) (S,a) ∧ 0<fittedDensity (S,a):=by
  let z:=critical A false a
  have m(i:Fin (p+1)):=mark_smooth_law r A S d g kp Kp sp ep eu ha [i]
  refine ⟨(ContDiffAt.sum (fun i _=>(m i).1)).neg,?_⟩
  have e:fittedDensity (S,a)=thresholdDensity A z:=by simp only [fittedDensity,thresholdDensity,fun i=>(m i).2,z]
  rw [e];exact density_positive A kp Kp sp _

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.mark_smooth_law
#print axioms SelfNormalized.EmpiricalPrice.density_smooth_law
