import SelfNormalized.Section827TaylorPhase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u v w : ℝ} {x y : ℂ}


namespace Scaled
open Complex (I)

def linearCoeff (s t:ℝ):ℂ := I*(s:ℂ)+(s:ℂ)*t
def constCoeff (t:ℝ):ℂ := 1-I*(t:ℂ)-(t:ℂ)^2/2
def squareCoeff (s t:ℝ):ℂ :=
  -(s:ℂ)^2/2+I*(t:ℂ)+(t:ℂ)^2 + I*(s:ℂ)^2*t/2
def quarticCoeff (s t:ℝ):ℂ :=
  (s:ℂ)^4/24-(t:ℂ)^2/2-I*(s:ℂ)^2*t/2
def oddPoly (s t w:ℝ):ℂ := linearCoeff s t*w+oddSymbol s t*(↑(w^3):ℂ)
def evenPoly (s t w:ℝ):ℂ := constCoeff t+squareCoeff s t*(↑(w^2):ℂ)+quarticCoeff s t*(↑(w^4):ℂ)
def wave (s t w:ℝ):ℂ := Complex.exp ((quadPhase s t w:ℂ)*I)

def gaussPoly (s:ℝ):ℂ := 1-(s:ℂ)^2/2+(s:ℂ)^4/8

theorem even_coeff (r s t:ℝ):
    constCoeff t+squareCoeff s t+quarticCoeff s t*r=gaussPoly s+evenSymbol r s t:=by
  unfold constCoeff squareCoeff quarticCoeff gaussPoly evenSymbol
  ring

theorem odd_poly (s t w:ℝ):
    let x:ℂ:=((s*w:ℝ):ℂ)*I
    let y:ℂ:=((t*(w^2-1):ℝ):ℂ)*I
    x+x^3/6+x*y=oddPoly s t w:=by
  intro x y
  unfold x y oddPoly linearCoeff oddSymbol
  push_cast
  have h:I^3= -I:=by rw [pow_succ,Complex.I_sq];ring
  rw [mul_pow _ I 3,h,show ((s:ℂ)*w*I)*((t:ℂ)*((w:ℂ)^2-1)*I)=
    (s:ℂ)*w*((t:ℂ)*((w:ℂ)^2-1))*I^2 by ring,Complex.I_sq]
  ring

theorem even_poly (s t w:ℝ):
    let x:ℂ:=((s*w:ℝ):ℂ)*I
    let y:ℂ:=((t*(w^2-1):ℝ):ℂ)*I
    1+x^2/2+x^4/24+y+y^2/2+x^2*y/2=evenPoly s t w:=by
  intro x y
  unfold x y evenPoly constCoeff squareCoeff quarticCoeff
  push_cast
  have h:I^4=1:=by rw [show 4=2*2 by rfl,pow_mul,Complex.I_sq];norm_num
  simp only [mul_pow,Complex.I_sq,h]
  ring

theorem wave_bounds (hs:|s|≤u) (ht:|t|≤u^2) (hw:|w|≤4):
    ‖(wave s t w-wave (-s) t w)/2 - oddPoly s t w‖≤24*(5*u)^5 ∧
    ‖(wave s t w+wave (-s) t w)/2 - evenPoly s t w‖≤32*(5*u)^6:=by
  let x:ℂ:=((s*w:ℝ):ℂ)*I
  let y:ℂ:=((t*(w^2-1):ℝ):ℂ)*I
  have hx:‖x‖≤5*u:=by
    unfold x
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have a:=mul_le_mul hs hw (abs_nonneg _) ((abs_nonneg _).trans hs)
    linarith [abs_nonneg s]
  have hy:‖y‖≤(5*u)^2:=by
    unfold y
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    have a:|w^2-1|≤25:=abs_le.mpr (by
      constructor<;>nlinarith [sq_nonneg w,(abs_le.mp hw).1,(abs_le.mp hw).2])
    exact (mul_le_mul ht a (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have he:‖Complex.exp x‖≤1:=(Complex.norm_exp_ofReal_mul_I _).le
  have hn:‖Complex.exp (-x)‖≤1:=by
    unfold x; rw [←neg_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]
  have hg:‖Complex.exp y‖≤1:=(Complex.norm_exp_ofReal_mul_I _).le
  have ep:wave s t w=Complex.exp (x+y):=by
    unfold wave x y quadPhase
    congr 1;push_cast;ring
  have en:wave (-s) t w=Complex.exp (-x+y):=by
    unfold wave x y quadPhase
    congr 1;push_cast;ring
  have o:x+x^3/6+x*y=oddPoly s t w:=odd_poly ..
  have e:1+x^2/2+x^4/24+y+y^2/2+x^2*y/2=evenPoly s t w:=even_poly ..
  rw [ep,en,←o,←e]
  exact ⟨odd_phase hx he hn hy hg,even_phase hx he hn hy hg⟩

theorem gauss_bound (hs:|s|≤u):
    ‖(exp (-s^2/2):ℂ)-gaussPoly s‖≤8*u^6:=by
  let z:ℂ:=((-s^2/2:ℝ):ℂ)
  have hz:‖z‖≤u^2:=by
    unfold z
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (by nlinarith [sq_nonneg s]: -s^2/2≤0)]
    nlinarith [sq_nonneg s,(abs_le.mp hs).1,(abs_le.mp hs).2]
  have he:‖Complex.exp z‖≤1:=by
    unfold z; rw [←Complex.ofReal_exp,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (exp_pos _),exp_le_one_iff]
    nlinarith [sq_nonneg s]
  have g:1+z+z^2/2=gaussPoly s:=by unfold z gaussPoly;push_cast;ring
  rw [Complex.ofReal_exp,←g]
  exact (rem3 hz he).trans_eq (by ring)

end Scaled
#print axioms Scaled.wave_bounds

end SelfNormalized.TwoRunBounds
end
