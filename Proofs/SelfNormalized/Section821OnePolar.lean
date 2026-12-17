import SelfNormalized.Section821OneFluctuation

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

namespace Trilinear
def unit (i:Fin k):Vec k:=fun j=>if i=j then 1 else 0

/-- Polarization works for repeated indices and for asymmetric raw
representations of the homogeneous cubic. -/
def coeff (f:Vec k→ℝ) (i j l:Fin k):=
  (f (unit i + unit j + unit l)-f (unit i + unit j - unit l)-
  f (unit i-unit j+unit l)-f (-unit i+unit j+unit l))/24

def Cubic (f:Vec k→ℝ):Prop:=
  ∀u:Vec k,f u=∑i,∑j,∑l, coeff f i j l*(u i*u j*u l)

theorem Cubic.add {f g:Vec k→ℝ} (hf:Cubic f) (hg:Cubic g):
    Cubic (fun u=>f u+g u):=by
  have e(i j l:Fin k):coeff (fun u=>f u+g u) i j l=coeff f i j l+coeff g i j l:=by
    unfold coeff;ring
  intro u;simp only [e,add_mul,sum_add_distrib,←hf u,←hg u]

theorem Cubic.smul {f:Vec k→ℝ} (hf:Cubic f) (a:ℝ):
    Cubic (fun u=>a*f u):=by
  have e(i j l:Fin k):coeff (fun u=>a*f u) i j l=a*coeff f i j l:=by
    unfold coeff;ring
  intro u;simp only [e,mul_assoc a,←mul_sum,←hf u]

theorem Cubic.sum {m:ℕ} {f:Fin m→Vec k→ℝ} (hf:∀i,Cubic (f i)):
    Cubic (fun u=>∑i,f i u):=by
  have e(i j l:Fin k):coeff (fun u=>∑h,f h u) i j l=∑h,coeff (f h) i j l:=by
    simp only [coeff,←sum_sub_distrib,sum_div]
  intro u;simp only [e,sum_mul]
  conv_lhs => arg 2;ext i;rw [hf i u]
  rw [sum_comm];apply sum_congr rfl;intro i _
  rw [sum_comm];apply sum_congr rfl;intro j _
  exact sum_comm

theorem monomial (a b c:Fin k):Cubic (fun u=>u a*u b*u c):=by
  have e(i j l:Fin k):coeff (fun u=>u a*u b*u c) i j l=
      (unit i a*unit j b*unit l c+unit i a*unit j c*unit l b+
       unit i b*unit j a*unit l c+unit i b*unit j c*unit l a+
       unit i c*unit j a*unit l b+unit i c*unit j b*unit l a)/6:=by
    simp only [coeff,Pi.add_apply,Pi.sub_apply,Pi.neg_apply];ring
  intro u
  simp only [e,div_mul_eq_mul_div,←sum_div,add_mul,sum_add_distrib]
  have h(i j l:Fin k):(∑x,∑y,∑z,unit x i * unit y j * unit z l*(u x*u y*u z))=u i*u j*u l:=by
    simp [unit,ite_mul,mul_ite,sum_ite_irrel]
  simp only [h];ring

theorem row (V:Fin k→Vec p) (t:ℝ) (w:Vec p):Cubic (fun u=>rowSkew V t u w):=by
  unfold rowSkew fitCubic fitQuadratic
  apply Cubic.add
  · apply Cubic.smul
    apply Cubic.sum; intro i
    apply Cubic.sum; intro j
    apply Cubic.sum; intro l
    simp only [fitDirection,sum_mul,mul_sum]
    apply Cubic.sum; intro a
    apply Cubic.sum; intro b
    apply Cubic.sum; intro c
    convert (monomial a b c).smul (V c i * V b j * V a l *
      fitHerm (fitIndex i+fitIndex j+fitIndex l) w) using 1
    funext u;ring
  · apply Cubic.smul
    apply Cubic.sum;intro i
    apply Cubic.sum;intro j
    simp only [fitDirection,sum_mul,mul_sum,squareDir]
    apply Cubic.sum;intro a
    apply Cubic.sum;intro b
    convert (monomial b a a).smul (V b i*V a j*(t/2)*
      fitHerm (fitIndex i+fitIndex j) w) using 1
    funext u;ring

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
