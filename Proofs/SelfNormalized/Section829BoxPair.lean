import SelfNormalized.Section828LogSegment
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
variable {K L q r H δ:ℝ} {a b c x y z:ℂ}

structure BoxPair (K q r:ℝ) (a b:ℂ):Prop where
  nn:0≤K
  left:‖a‖≤K
  right:‖b‖≤K
  diff:‖a-b‖≤K*q*r

structure BoxTriple (K q H δ:ℝ) (a b c:ℂ):Prop where
  first:BoxPair K q |H| a b
  step:BoxPair K q δ c b
  rem:‖a-b+(↑(H/δ):ℂ)*(c-b)‖≤K*q^2*(H^2+δ*|H|)

theorem BoxPair.one (qn:0≤q) (rn:0≤r):BoxPair 1 q r 1 1:=by
  refine ⟨zero_le_one,(norm_one).le,(norm_one).le,?_⟩
  rw [sub_self,norm_zero]
  positivity

theorem BoxTriple.one (qn:0≤q) (dn:0≤δ):BoxTriple 1 q H δ 1 1 1:=by
  refine ⟨BoxPair.one qn (abs_nonneg _),BoxPair.one qn dn,?_⟩
  rw [sub_self,mul_zero,add_zero,norm_zero]
  positivity

theorem BoxPair.mul (f:BoxPair K q r a b) (g:BoxPair L q r x y)
    (qn:0≤q) (rn:0≤r):BoxPair (4*K*L) q r (a*x) (b*y):=by
  have kn:=f.nn
  have ln:=g.nn
  have kl:K*L≤4*K*L:=by linarith only [mul_nonneg kn ln]
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [norm_mul]
    exact (mul_le_mul f.left g.left (norm_nonneg _) kn).trans kl
  · rw [norm_mul]
    exact (mul_le_mul f.right g.right (norm_nonneg _) kn).trans kl
  rw [show a*x-b*y=(a-b)*x+b*(x-y) by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul]
  refine (add_le_add (mul_le_mul f.diff g.left (norm_nonneg _) (by positivity))
    (mul_le_mul f.right g.diff (norm_nonneg _) kn)).trans ?_
  linarith only [show 0≤K*L*q*r by positivity]

theorem BoxTriple.mul (f:BoxTriple K q H δ a b c) (g:BoxTriple L q H δ x y z)
    (qn:0≤q) (dp:0<δ):BoxTriple (4*K*L) q H δ (a*x) (b*y) (c*z):=by
  have kn:=f.first.nn
  have ln:=g.first.nn
  refine ⟨f.first.mul g.first qn (abs_nonneg _),f.step.mul g.step qn dp.le,?_⟩
  let t:ℂ:=↑(H/δ)
  have tn:‖t‖=|H|/δ:=by
    rw [show t=↑(H/δ) from rfl,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos dp]
  rw [show a*x-b*y+↑(H/δ)*(c*z-b*y)=
      (a-b+t*(c-b))*y+b*(x-y+t*(z-y))+
      ((a-b)*(x-y)+t*((c-b)*(z-y))) by unfold t;ring]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) (norm_add_le ..)).trans ?_)
  simp only [norm_mul,tn]
  have i:=mul_le_mul f.rem g.first.right (norm_nonneg _) (by positivity)
  have j:=mul_le_mul f.first.right g.rem (norm_nonneg _) kn
  have l:=mul_le_mul f.first.diff g.first.diff (norm_nonneg _) (by positivity)
  have m:=mul_le_mul_of_nonneg_left
    (mul_le_mul f.step.diff g.step.diff (norm_nonneg _) (by positivity))
    (show 0≤|H|/δ by positivity)
  refine (add_le_add (add_le_add i j) (add_le_add l m)).trans ?_
  have eq:|H|/δ*(K*q*δ*(L*q*δ))=K*L*q^2*δ*|H|:=by field_simp;ring
  rw [eq,←sq_abs H]
  linarith only [show 0≤K*L*q^2*(|H|^2+δ*|H|) by positivity]

end SelfNormalized.TwoRunBounds.Pop
end
