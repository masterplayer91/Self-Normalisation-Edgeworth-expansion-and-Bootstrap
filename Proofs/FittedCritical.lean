import CriticalCurve
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification EmpiricalGaussian OperatorCylinder EmpiricalCalibration
open GaussianOrthant (bil)

def factorOf {p:ℕ}(R:M p):M p:=by classical exact if h:R.PosSemidef then h.sqrt else 0

theorem gram_factorOf {p:ℕ}(R:M p)(h:R.PosSemidef):gram (factorOf R)=R:=by
  have tr:h.sqrt.transpose=h.sqrt:=by rw [←Matrix.conjTranspose_eq_transpose_of_trivial];exact h.posSemidef_sqrt.1
  simp [factorOf,h,gram,tr,h.sqrt_mul_self]

theorem ps_of_spectrum {p:ℕ}(R:M p)(sym:R.transpose=R){κ K:ℝ}(kp:0≤κ)(sp:spectrum R κ K):R.PosSemidef:=by
  constructor
  · change R.conjTranspose=R;rw [Matrix.conjTranspose_eq_transpose_of_trivial,sym]
  · intro z;rw [show star z=z from star_trivial z]
    have b:bil R z z=dotProduct z (R.mulVec z):=by simp [bil,Matrix.mulVec,dotProduct,Finset.mul_sum]
    rw [←b];exact (mul_nonneg kp (Finset.sum_nonneg (fun i _=>sq_nonneg (z i)))).trans (sp z).1

def contamCorr {p:ℕ}(R:M p)(y:Vec p)(t:ℝ):M p:=fun i j=>(R i j+t*(y i*y j-R i j))/
    (sqrt (1+t*((y i)^2-1))*sqrt (1+t*((y j)^2-1)))
def tangentCorr {p:ℕ}(R:M p)(y:Vec p):M p:=fun i j=>corrInfluence (R i j) (y i) (y j)

/-- Influence of a contaminating row on the *actual* Gaussian fitted critical
value for one-sided simultaneous coverage. Only the correlation matrix's
primitive spectral bounds and unit diagonal are required. -/
theorem fitted_critical_influence {p:ℕ}(R:M (p+1))(sym:R.transpose=R)(unit:∀i,R i i=1)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum R κ K)(y:Vec (p+1))
    {a η:ℝ}(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    let A:=factorOf R
    let z:=critical A false a
    HasDerivAt (fun t=>critical (factorOf (contamCorr R y t)) false a)
      (quantileInfluence (fun i j=>ddWord (factorBox A (fun _=>Iic z)) [i,j] 0) R (thresholdDensity A z) y) 0:=by
  intro A z
  let S:=contamCorr R y;let H:=tangentCorr R y;let D:=fun t=>factorOf (S t)
  have s0:S 0=R:=by ext i j;simp [S,contamCorr]
  have sc(t): (S t).transpose=S t:=by
    ext i j;have r:=congrFun (congrFun sym i) j;change R j i=R i j at r
    simp [S,contamCorr,Matrix.transpose_apply,r,mul_comm]
  have hc:H.transpose=H:=by
    ext i j;have r:=congrFun (congrFun sym i) j;change R j i=R i j at r
    simp [H,tangentCorr,corrInfluence,Matrix.transpose_apply,r,mul_comm,add_comm]
  have ds(i j):HasDerivAt (fun t=>S t i j) (H i j) 0:=corr_direction _ _ _
  have se:spectrum (S 0) κ K:=s0 ▸ sp
  have loc:=local_spectrum S kp se (fun i j=>(ds i j).continuousAt)
  have eg:∀ᶠt in 𝓝 (0:ℝ),gram (D t)=S t:=by
    filter_upwards [loc] with t st;exact gram_factorOf _ (ps_of_spectrum _ (sc t) (half_pos kp).le st)
  have cg(i j):HasDerivAt (fun t=>gram (D t) i j) (H i j) 0:= (ds i j).congr_of_eventuallyEq (by filter_upwards [eg] with t eq;rw [eq])
  have dg:∀ᶠt in 𝓝 (0:ℝ),∀i,gram (D t) i i=1:=by
    have each (i:Fin (p+1)):∀ᶠt in 𝓝 (0:ℝ),0<1+t*((y i)^2-1):=(show ContinuousAt (fun t:ℝ=>1+t*((y i)^2-1)) 0 by fun_prop).eventually (isOpen_Ioi.mem_nhds (by simp))
    filter_upwards [eg,eventually_all.mpr each] with t e h
    intro i;rw [e];dsimp [S,contamCorr];rw [unit,mul_self_sqrt (h i).le,←pow_two,div_self (h i).ne']
  have sg:spectrum (gram (D 0)) κ K:=(mem_of_mem_nhds eg) ▸ se
  have q:=critical_curve D H hc kp Kp sg dg cg (fun _=>a) (hasDerivAt_const _ _) ep eu ha
  have d0:D 0=A:=congrArg factorOf s0
  dsimp only at q;rw [d0] at q
  convert q using 1
  unfold quantileInfluence varianceInfluence covBoundary;dsimp only [H,tangentCorr];simp_rw [mul_comm (corrInfluence _ _ _)];ring

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_critical_influence
