import SelfNormalized.Section820OneBound
import SelfNormalized.Section814ColTail
import SelfNormalized.Section820Spike
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811 RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

def trimmed (I:Finset (Fin n)) (y:Vec n) (r:ℝ):Vec n:=fun i=>if i∈I then y i/r else 0

theorem trimmed_unit (I:Finset (Fin n)) (y:Vec n) {r:ℝ} (rp:0<r)
    (eq:r^2=∑i∈I,y i^2):
    ∑i,trimmed I y r i^2=1:=by
  simp only [trimmed,ite_pow,zero_pow (by decide:2≠0),←sum_filter,div_pow]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,←Finset.sum_div,←eq]
  exact div_self (by positivity)

theorem trimmed_sn (I:Finset (Fin n)) (y w:Vec n) {r:ℝ} (rp:0<r)
    (eq:r^2=∑i∈I,y i^2):
    let a:=trimmed I y r
    linW a w / √(1+quadQ a w) = partialSN I (fun i=>w i*y i):=by
  intro a
  have u:∑i,a i^2=1:=trimmed_unit I y rp eq
  have h:1+quadQ a w=(∑i∈I,(w i*y i)^2)/r^2:=by
    have e:1+quadQ a w=∑i,(w i*a i)^2:=by
      unfold quadQ
      conv_lhs=>lhs;rw [←u]
      rw [←sum_add_distrib]
      exact sum_congr rfl fun _ _=>by ring
    rw [e]
    simp only [a,trimmed,mul_ite,mul_zero,ite_pow,zero_pow (by decide:2≠0),
      ←sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_div]
    exact sum_congr rfl fun _ _=>by ring
  have l:linW a w=(∑i∈I,w i*y i)/r:=by
    simp only [linW,a,trimmed,ite_mul,zero_mul,←sum_filter,Finset.filter_mem_eq_inter,
      Finset.univ_inter,Finset.sum_div]
    exact sum_congr rfl fun _ _=>by ring
  rw [l,h,Real.sqrt_div (by positivity),Real.sqrt_sq rp.le]
  exact div_div_div_cancel_right₀ rp.ne' _ _

end OrdinaryWildThreeHalves.EvenFit.One
