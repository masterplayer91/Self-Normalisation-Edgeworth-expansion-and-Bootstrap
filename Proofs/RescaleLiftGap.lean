import BoundedEndpointRates
import EmpiricalUnits
open MeasureTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

def unitCoeff {p d:ℕ}(a:Vec p)(e:Fin p→Fin (d+1)):ℝ:=∏j,(a j)^(e j:ℕ)

private theorem coeff_lower {p d:ℕ}{c:ℝ}(cp:0<c)(c1:c≤1)(a:Vec p)(low:∀i,c≤a i)
    (e:Fin p→Fin (d+1))(he:e∈liftIndices p d):c^d≤unitCoeff a e:=by
  have degree: (∑j,(e j:ℕ))≤d:=(Finset.mem_filter.mp he).2.2
  calc c^d ≤ c^(∑j,(e j:ℕ)):=pow_le_pow_of_le_one cp.le c1 degree
       _ =∏j,c^(e j:ℕ):=Finset.prod_pow_eq_pow_sum _ _ _ |>.symm
       _ ≤ unitCoeff a e:=Finset.prod_le_prod (fun i _=>pow_nonneg cp.le _) (fun i _=>pow_le_pow_left₀ cp.le (low i) _)

/-- Scaling each coordinate by a_i≥c>0 transforms the entire Cramér cutoff
by the explicit factor c^{-d} for the lift of degree up to d (take c≤1).
The gap parameter remains identical. -/
theorem liftGap_scale {p d:ℕ}(P:RowLaw p)(a:Vec p){b ρ c:ℝ}(cp:0<c)(c1:c≤1)
    (low:∀i,c≤a i)(gap:liftGap P d b ρ):liftGap (scaleLaw a P) d (b/c^d) ρ:=by
  intro t high
  let s:=fun e=>t e*unitCoeff a e
  have bound(e)(he:e∈liftIndices p d): (c^d)^2*(t e)^2≤(s e)^2:=by
    have g:=coeff_lower cp c1 a low e he
    rw [show (s e)^2=(unitCoeff a e)^2*(t e)^2 by dsimp only [s];ring]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg cp.le _) g 2) (sq_nonneg _)
  have lower:b^2≤∑e∈liftIndices p d,(s e)^2:=by
    calc b^2=(c^d)^2*(b/c^d)^2:=by field_simp
         _ ≤ (c^d)^2*(∑e∈liftIndices p d,(t e)^2):=mul_le_mul_of_nonneg_left high (sq_nonneg _)
         _ = ∑e∈liftIndices p d,(c^d)^2*(t e)^2:=Finset.mul_sum ..
         _ ≤ _:=Finset.sum_le_sum bound
  let f (x:Vec p):ℂ:=Complex.exp (Complex.I*((∑e∈liftIndices p d,t e*∏j,(x j)^(e j:ℕ)):ℝ))
  have me:Measurable f:=by dsimp only [f];fun_prop
  change ‖∫x,f x ∂(P:Measure (Vec p)).map (units a)‖≤ρ
  rw [integral_map (units_measurable a).aemeasurable me.aestronglyMeasurable]
  have eq (x:Vec p):f (units a x)=Complex.exp (Complex.I*((∑e∈liftIndices p d,s e*∏j,(x j)^(e j:ℕ)):ℝ)):=by
    dsimp only [f,units,s,unitCoeff];simp_rw [mul_pow,Finset.prod_mul_distrib,mul_assoc]
  simp_rw [eq];exact gap s lower

theorem positive_scale_coverage {n p:ℕ}[NeZero n][NeZero p](P:RowLaw p)(d:Vec p)(pd:∀i,0<d i)
    (j:Method){η a:ℝ}(ep:0<η)(el:η≤1/2)(al:a∈Icc η (1-η)):
    coverage (scaleLaw d P) (rule (n:=n) j η) a=coverage P (rule (n:=n) j η) a:=by
  have eu:η≤1:=by linarith
  have ap:=ep.trans_le al.1
  have au:a≤1:=by linarith [al.2]
  rw [coverage_eq _ j ep eu ap au,coverage_eq P j ep eu ap au,pivotLaw_reunit j η d (fun i=>(pd i).ne') (fun _=>pd)]
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.liftGap_scale
