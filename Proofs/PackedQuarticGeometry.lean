import CoreCoordinates
import OperatorFitRegions
import ClosedCubePieces
open Real MeasureTheory Finset Set
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalReservoir BootstrapInterpolation
def diagMap {k:ℕ}(w:Fin k→ℝ):EV k→L[ℝ]EV k:=
  LinearMap.toContinuousLinearMap
    {toFun:=diag w,map_add':=by intro x y;ext i;change w i*(x i+y i)=w i*x i+w i*y i;ring
     map_smul':=by intro c x;ext i;change w i*(c*x i)=c*(w i*x i);ring}
theorem diagMap_norm {k:ℕ}(w:Fin k→ℝ)(cap:∀i,|w i|≤1):‖diagMap w‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x;exact (coord_equivNorm w (l:=0) le_rfl (fun _=>abs_nonneg _) cap x).2

def qlow {k:ℕ}(d:Fin k→ℕ):EV k→L[ℝ]EV k:=diagMap (fun i=>if d i=1 then 1 else 0)
def qhigh {k:ℕ}(d:Fin k→ℕ):EV k→L[ℝ]EV k:=diagMap (fun i=>if d i=1 then 0 else 1)
def qfitLoad {k:ℕ}(d:Fin k→ℕ)(h:ℝ):EV k→L[ℝ]EV k:=diagMap (fun i=>if d i=1 then h else 1)
def qrowLoad {k:ℕ}(d:Fin k→ℕ)(h:ℝ):EV k→L[ℝ]EV k:=diagMap (fun i=>h^(d i-1))
def qsmallLoad {k:ℕ}(d:Fin k→ℕ)(h:ℝ):EV k→L[ℝ]EV k:=diagMap (fun i=>h^(d i-2))
theorem row_load_norm {k:ℕ}(d:Fin k→ℕ){h:ℝ}(h0:0≤h)(hp:h≤1):
    ‖qlow d‖≤1 ∧ ‖qhigh d‖≤1 ∧ ‖qrowLoad d h‖≤1 ∧ ‖qsmallLoad d h‖≤1:=by
  refine ⟨diagMap_norm _ (fun i=>by split <;> norm_num),diagMap_norm _ (fun i=>by split <;> norm_num),?_,?_⟩ <;>
    apply diagMap_norm <;>intro i <;>simp only [abs_pow,abs_of_nonneg h0] <;>exact pow_le_one₀ h0 hp
def qA {k:ℕ}(d:Fin k→ℕ)(h:ℝ):EV k×EV k→L[ℝ]EV k:=
  (1/2:ℝ) • ((h • qsmallLoad d h).comp (ContinuousLinearMap.fst ℝ (EV k) (EV k))+
    (qhigh d).comp (ContinuousLinearMap.snd ℝ (EV k) (EV k)))
theorem qA_norm {k:ℕ}(d:Fin k→ℕ){h:ℝ}(hp:0≤h)(h1:h≤1):‖qA d h‖≤1:=by
  obtain ⟨_,qh,_,qs⟩:=row_load_norm d hp h1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one;intro v
  change ‖(1/2:ℝ) • (h • (qsmallLoad d h) v.1+(qhigh d) v.2)‖≤_
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have t:‖(qsmallLoad d h) v.1‖≤‖v‖:=((qsmallLoad d h).le_opNorm _).trans ((mul_le_mul_of_nonneg_right qs (norm_nonneg _)).trans (by simpa using norm_fst_le v))
  have s:‖(qhigh d) v.2‖≤‖v‖:=((qhigh d).le_opNorm _).trans ((mul_le_mul_of_nonneg_right qh (norm_nonneg _)).trans (by simpa using norm_snd_le v))
  have b:=norm_add_le (h • (qsmallLoad d h) v.1) ((qhigh d) v.2)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hp] at b
  linarith only [s,b,(mul_le_of_le_one_left (norm_nonneg ((qsmallLoad d h) v.1)) h1).trans t]

theorem qA_action {k:ℕ}(d:Fin k→ℕ)(dp:∀i,0<d i)(h:ℝ)(s z:EV k):
    (2:ℝ) • qA d h (z+qlow d s,s)=qfitLoad d h (s+qrowLoad d h z):=by
  ext i
  change 2*((1/2)*(h*(h^(d i-2)*(z i+(if d i=1 then 1 else 0)*s i))+(if d i=1 then 0 else 1)*s i))=
    (if d i=1 then h else 1)*(s i+h^(d i-1)*z i)
  by_cases eq:d i=1
  · simp only [eq,Nat.reduceSubDiff,pow_zero,if_true,one_mul,zero_mul,add_zero];ring
  · have ee:d i-1=(d i-2)+1:=by have:=dp i;omega
    rw [if_neg eq,if_neg eq,if_neg eq,ee,pow_succ];ring

theorem qA_axis {k:ℕ}(d:Fin k→ℕ)(h:ℝ)(z:EV k):qA d h (z,0)=(h/2) • qsmallLoad d h z:=by
  ext i;change (1/2)*(h*(h^(d i-2)*z i)+(if d i=1 then 0 else 1)*((0:EV k) i))=(h/2)*(h^(d i-2)*z i)
  change (1/2)*(h*(h^(d i-2)*z i)+(if d i=1 then 0 else 1)*0)=(h/2)*(h^(d i-2)*z i);ring
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.qA_action
