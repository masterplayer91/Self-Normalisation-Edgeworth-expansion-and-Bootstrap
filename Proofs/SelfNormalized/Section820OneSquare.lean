import SelfNormalized.Section820OneNorm
import SelfNormalized.Section820OneCubic
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811 RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

theorem tail_square (wt:weightClass ν B) (bn:0≤B)
    (y:Vec n) (I:Finset (Fin n)) {r q D:ℝ} (rp:0<r) (eq:r^2=∑i∈I,y i^2)
    (dp:0<D) (qu:q^2+1≤4*D^2)
    (cap:∀i,8*(B^2+1)*D*|trimmed I y r i|≤1):
    (sample ν n).real {v|q^2+2≤(partialSN univ (fun i=>v i*y i))^2} ≤
      8*exp (-(q^2/2) + (Iᶜ.card:ℝ) +
         cubicCost B*(2*D)^3*(∑i,|trimmed I y r i|^3)):=by
  let a:=trimmed I y r
  let m:ℝ:=Iᶜ.card
  have mn:0≤m:=by unfold m; positivity
  have cc:0≤cubicCost B:=by unfold cubicCost;positivity
  by_cases lc:0<q^2+1-m
  swap
  · have us:0≤∑i,|a i|^3:=sum_nonneg fun _ _=>by positivity
    refine measureReal_le_one.trans ?_
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_exp_iff.mpr
      (add_nonneg (by change 0≤ -(q^2/2)+m;linarith) (by positivity)))
  let t:=√(q^2+1-m)
  have tp:0<t:=sqrt_pos.mpr lc
  have tt:t^2=q^2+1-m:=Real.sq_sqrt lc.le
  have td:t≤2*D:=by nlinarith
  let ε:=1/(8*(B^2+1)*D)
  have ep:0<ε:=by unfold ε;positivity
  have hard:4*t*ε*(B^2+1)≤1:=by
    unfold ε
    rw [show 4*t*(1/(8*(B^2+1)*D))*(B^2+1)=t/(2*D) by field_simp;ring]
    exact (div_le_one (by positivity)).mpr td
  have se:t*ε≤1:=by nlinarith [mul_nonneg (show 0≤t*ε by positivity) (sq_nonneg B)]
  have small:16*(B^2+1)^2*ε^2*t^2≤1:=by
    exact (show _=(4*t*ε*(B^2+1))^2 by ring).le.trans (pow_le_one₀ (by positivity) hard)
  have ht:t*ε*B≤1:=by
    have h:B≤4*(B^2+1):=by nlinarith [sq_nonneg (B-1)]
    linarith only [hard,mul_le_mul_of_nonneg_left h (show 0≤t*ε by positivity)]
  have hk:t^2*ε^2*(B^2+1)≤1:=by
    linarith only [mul_le_mul_of_nonneg_left hard (show 0≤t*ε by positivity),se]
  have unit:=trimmed_unit I y rp eq
  have aa(i):|a i|≤ε:=by
    unfold ε
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact cap i
  have pos:=col_tail_cubic ν wt bn a se small tp ep unit aa ht hk
  have neg:=col_tail_cubic ν wt bn (fun i=> -a i) se small tp ep
      (by simpa only [neg_sq] using unit) (fun i=>by simpa only [abs_neg] using aa i) ht hk
  simp only [linW,neg_mul,sum_neg_distrib,quadQ,neg_sq,neg_div,abs_neg] at neg
  let Z:=fun v=>linW a v/√(1+quadQ a v)
  have sub:{v|q^2+2≤(partialSN univ (fun i=>v i*y i))^2}⊆{v|t<Z v}∪{v|t< -Z v}:=by
    intro v h
    have z:=deleted_rows_sq Iᶜ (fun i=>v i*y i)
    rw [compl_compl,←trimmed_sn I y v rp eq] at z
    have z':t^2 < Z v^2:=by
      change _≤m+Z v^2 at z
      have u:=le_trans h z
      linarith
    change t<Z v ∨ t< -Z v
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2)]
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
      ((add_le_add pos neg).trans ?_))
  rw [←two_mul,←mul_assoc,show (2:ℝ)*4=8 by norm_num]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add ?_ ?_)) (by norm_num)
  · change -(t^2/2) ≤ -(q^2/2)+m
    linarith
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ tp.le td 3) cc) (sum_nonneg fun _ _=>by positivity)

end OrdinaryWildThreeHalves.EvenFit.One
