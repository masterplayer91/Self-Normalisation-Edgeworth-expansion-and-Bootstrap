import SelfNormalized.Section821OnePolar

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

theorem cubic_integral (V:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)):
    Cubic (fun u=>∫w in E,rowSkew V t u w ∂fitStd p):=by
  let F:=fun w u=>rowSkew V t u w
  let G:=fun i j l w=>coeff (F w) i j l
  have i(u):IntegrableOn (fun w=>F w u) E (fitStd p):=
    ((row_skew_mem ..).integrable (by norm_num)).integrableOn
  have gi(a b c):IntegrableOn (G a b c) E (fitStd p):=by
    unfold G coeff
    exact ((((i _).sub (i _)).sub (i _)).sub (i _)).div_const _
  have e(a b c):(∫w in E,G a b c w ∂fitStd p)=
      coeff (fun u=>∫w in E,rowSkew V t u w ∂fitStd p) a b c:=by
    unfold G coeff
    erw [integral_div,integral_sub (((i _).sub (i _)).sub (i _)) (i _),
      integral_sub ((i _).sub (i _)) (i _),integral_sub (i _) (i _)]
  intro u
  let H:=fun a b c w=>G a b c w*(u a*u b*u c)
  have ii(a b c):IntegrableOn (H a b c) E (fitStd p):=(gi a b c).mul_const _
  have ij(a b):IntegrableOn (fun w=>∑c,H a b c w) E (fitStd p):=
    integrable_finset_sum _ (fun c _=>ii a b c)
  have ik(a):IntegrableOn (fun w=>∑b,∑c,H a b c w) E (fitStd p):=
    integrable_finset_sum _ (fun b _=>ij a b)
  have eq:rowSkew V t u=fun w=>∑a,∑b,∑c,H a b c w:=funext fun w=>row V t w u
  dsimp only
  rw [eq,integral_finset_sum _ (fun a _=>ik a)]
  apply sum_congr rfl;intro a _
  rw [integral_finset_sum _ (fun b _=>ij a b)]
  apply sum_congr rfl;intro b _
  rw [integral_finset_sum _ (fun c _=>ii a b c)]
  apply sum_congr rfl;intro c _
  unfold H;rw [integral_mul_const,e]

def tensor (V:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)):=
  coeff (fun u=>∫w in E,rowSkew V t u w ∂fitStd p)

theorem skew_identity (V:Fin k→Vec p) (t:ℝ) (E:Set (Vec p)) (J:Fin k→Fin p) (x:Rows n p):
    baseSkew V E t J x=(fitStd p).real E+
    ∑a,∑b,∑c,tensor V t E a b c*(∑i,c3 x (J a) (J b) (J c) i):=by
  unfold baseSkew
  congr 1
  have h(i:Fin n):(∫w in E,rowSkew V t (centeredDesign J x i) w ∂fitStd p)=
      ∑a,∑b,∑c,tensor V t E a b c*c3 x (J a) (J b) (J c) i:=
    cubic_integral V t E (centeredDesign J x i)
  simp only [h,mul_sum]
  rw [sum_comm];apply sum_congr rfl;intro a _
  rw [sum_comm];apply sum_congr rfl;intro b _
  exact sum_comm

theorem coeff_bound {f:Vec k→ℝ} {R:ℝ} (h:∀u:Vec k,(∀i,|u i|≤3)→ |f u|≤R)
    (a b c:Fin k): |coeff f a b c|≤R:=by
  have e(i j:Fin k):|unit i j|≤1:=by unfold unit;split<;>norm_num
  have q:=h (unit a+unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have r:=h (unit a+unit b-unit c) (fun i=>(abs_sub ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have s:=h (unit a-unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_sub ..).trans (add_le_add (e a i) (e b i))) (e c i)).trans (by norm_num)))
  have l:=h (-unit a+unit b+unit c) (fun i=>(abs_add_le ..).trans
    ((add_le_add ((abs_add_le ..).trans (add_le_add ((abs_neg _).le.trans (e a i))
      (e b i))) (e c i)).trans (by norm_num)))
  unfold coeff
  apply abs_le.mpr
  constructor<;>linarith only [(abs_le.mp q).1,(abs_le.mp q).2,(abs_le.mp r).1,(abs_le.mp r).2,
    (abs_le.mp s).1,(abs_le.mp s).2,(abs_le.mp l).1,(abs_le.mp l).2]

end Trilinear
end OrdinaryWildThreeHalves.EvenFit.One
