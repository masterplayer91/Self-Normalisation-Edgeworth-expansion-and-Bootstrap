import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open Real
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1200000

/-- A reflected pair of factors with a common amplitude A and relative
first differences s and centered second difference t. -/
structure PairBudget (u v w:ℂ) (A s t:ℝ):Prop where
  nu:‖u‖≤A
  nv:‖v‖≤A
  nw:‖w‖≤A
  left:‖u-w‖≤A*s
  right:‖v-w‖≤A*s
  both:‖u+v-2*w‖≤A*t

namespace PairBudget
variable {u v w x y z:ℂ} {A B s t h l:ℝ}

private theorem norm_times {u v:ℂ} (a:‖u‖≤A) (b:‖v‖≤B):‖u*v‖≤A*B:=by
  rw [norm_mul]
  exact mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a)

private theorem diff_times (a:‖w‖≤A) (b:‖x‖≤B) (p:‖u-w‖≤A*s) (q:‖x-z‖≤B*h):
    ‖u*x-w*z‖≤A*B*(s+h):=by
  rw [show u*x-w*z=(u-w)*x+w*(x-z) by ring]
  exact (norm_add_le ..).trans
    ((add_le_add (norm_times p b) (norm_times a q)).trans_eq (by ring))

/-- Mixed first differences are the only additional second-order cost. -/
theorem mul (p:PairBudget u v w A s t) (q:PairBudget x y z B h l):
    PairBudget (u*x) (v*y) (w*z) (A*B) (s+h) (t+l+2*s*h):=by
  refine ⟨norm_times p.nu q.nu,norm_times p.nv q.nv,norm_times p.nw q.nw,
    diff_times p.nw q.nu p.left q.left, diff_times p.nw q.nv p.right q.right,?_⟩
  have e:u*x+v*y-2*(w*z)=
      ((u+v-2*w)*z+w*(x+y-2*z))+((u-w)*(x-z)+(v-w)*(y-z)):=by ring
  rw [e]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (norm_times p.both q.nw) (norm_times p.nw q.both)))
    ((norm_add_le ..).trans
    (add_le_add (norm_times p.left q.left) (norm_times p.right q.right)))).trans_eq ?_)
  ring

/-- The cross terms involve ordered pairs of distinct factors. -/
theorem pow (p:PairBudget u v w A s t) (m:ℕ):
    PairBudget (u^m) (v^m) (w^m) (A^m) (m*s)
      (m*t+((m:ℝ)^2-m)*s^2):=by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul,zero_pow (by decide:2≠0),
      sub_self,add_zero,mul_zero]
    constructor <;> norm_num
  | succ m ih =>
    rw [pow_succ,pow_succ,pow_succ,pow_succ,Nat.cast_succ,
      show ((m:ℝ)+1)*s=m*s+s by ring,
      show ((m:ℝ)+1)*t+(((m:ℝ)+1)^2-(m+1))*s^2=
        m*t+((m:ℝ)^2-m)*s^2+t+2*(m*s)*s by ring]
    exact ih.mul p
end PairBudget

#print axioms PairBudget.pow

end SelfNormalized.TwoRunBounds.Pop
end
