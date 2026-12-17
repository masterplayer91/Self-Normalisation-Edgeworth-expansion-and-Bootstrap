import FittedGaussianPrice
open MeasureTheory Real Set Filter Finset Metric
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification EmpiricalReservoir
theorem fitted_tight_corner {p:ℕ}[Nonempty (Fin p)]{R:Entries p}{z h β s K L F:ℝ}
    (m:Tensor3 p)(c:ℝ)(y:Vec p)(hp:0<h)(k0:0≤K)(lp:0<L)(fp:0≤F)
    (R1:‖R‖≤1)(bz:|z|≤L)(cm:|c|≤L*‖m‖)(bm:‖m‖≤s)(sp:0≤s)
    (bs:β≤1)(s2:(h*s)^2≤K*β)
    (ck:‖y-(fun _=>z)-(fun _=>h*c)‖≤F*β):
    ‖(R,z)‖≤1+L ∧ ‖y‖≤1+L+L*(1+K)+F:=by
  have sh:h*s≤1+K:=by
    have q:sqrt (K*β)≤1+K:=le_trans (sqrt_le_sqrt (by simpa using mul_le_mul_of_nonneg_left bs k0)) (by
      rw [sqrt_le_iff];constructor <;> nlinarith only [k0,sq_nonneg K])
    exact (le_sqrt_of_sq_le s2).trans q
  have v:‖(fun _:Fin p=>h*c)‖≤L*(1+K):=by
    rw [pi_norm_const,Real.norm_eq_abs,abs_mul,abs_of_pos hp]
    nlinarith only [mul_le_mul_of_nonneg_left cm hp.le,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bm hp.le) lp.le,mul_le_mul_of_nonneg_left sh lp.le]
  have nc:‖(fun _:Fin p=>z)‖≤L:=by simpa only [pi_norm_const,Real.norm_eq_abs] using bz
  have e:y=(y-(fun _=>z)-(fun _=>h*c))+(fun _=>h*c)+(fun _=>z):=by abel
  have prod:‖(R,z)‖≤1+L:=by rw [Prod.norm_def,max_le_iff,Real.norm_eq_abs];constructor <;> linarith
  refine ⟨prod,?_⟩
  calc ‖y‖=‖(y-(fun _=>z)-(fun _=>h*c))+(fun _=>h*c)+(fun _=>z)‖:=congrArg norm e
       _ ≤ _ :=by
         have j:=norm_add_le (y-(fun _=>z)-(fun _=>h*c)) (fun _=>h*c)
         have l:=norm_add_le ((y-(fun _=>z)-(fun _=>h*c))+(fun _=>h*c)) (fun _=>z)
         nlinarith only [l,j,v,nc,ck,mul_le_mul_of_nonneg_left bs fp]
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.fitted_tight_corner
