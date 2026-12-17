import MarkedNoise
import Mathlib.Data.Complex.ExponentialBounds
open Real Set Filter Finset
open scoped Topology BigOperators
noncomputable section
namespace SelfNormalized.MarkedCountBands
open EmpiricalContamination
def mass (n k j:ℕ):ℝ:=(n.choose j:ℝ)*((k:ℝ)/n)^j*(1-(k:ℝ)/n)^(n-j)
def pois (k j:ℕ):ℝ:=(k:ℝ)^j/j.factorial*exp (-(k:ℝ))
theorem band (k:ℕ)(J:Finset ℕ):Tendsto (fun n=>∑j∈J,mass n k j) atTop (𝓝 (∑j∈J,pois k j)):=
 tendsto_finset_sum J (fun j _=>binomial_poisson_limit k j)
theorem numeric:
 (91/100:ℝ)<∑j∈({0,1,2}:Finset ℕ),pois 1 j ∧
 (55/100:ℝ)<∑j∈({1,2}:Finset ℕ),pois 1 j ∧
 (18/100:ℝ)<pois 1 2 ∧
 (12/100:ℝ)<∑j∈({4,5}:Finset ℕ),pois 2 j ∧
 (55/100:ℝ)<∑j∈({0,2}:Finset ℕ),pois 1 j ∧
 (53/100:ℝ)<∑j∈({0,1,4,5}:Finset ℕ),pois 2 j:=by
 have h:exp 1<2719/1000:=lt_trans exp_one_lt_d9 (by norm_num)
 have p:=exp_pos (1:ℝ)
 have sq:(exp 1)^2<(2719/1000:ℝ)^2:=sq_lt_sq' (by linarith) h
 have e1:(1000/2719:ℝ)<exp (-1):=by rw [exp_neg,lt_inv_comm₀ (by norm_num) p];norm_num;linarith
 have e2:(1000/2719:ℝ)^2<exp (-2):=by
   rw [show (-2:ℝ)=(-1)+(-1) by norm_num,exp_add,←pow_two]
   exact sq_lt_sq' (by linarith [exp_pos (-1)]) e1
 norm_num [pois,Nat.factorial] <;> constructor <;> try linarith
 all_goals repeat' constructor
 all_goals linarith
theorem eventual_bands:∀ᶠ n:ℕ in atTop,
 (91/100:ℝ)<∑j∈({0,1,2}:Finset ℕ),mass n 1 j ∧
 (55/100:ℝ)<∑j∈({1,2}:Finset ℕ),mass n 1 j ∧
 (18/100:ℝ)<mass n 1 2 ∧
 (12/100:ℝ)<∑j∈({4,5}:Finset ℕ),mass n 2 j ∧
 (55/100:ℝ)<∑j∈({0,2}:Finset ℕ),mass n 1 j ∧
 (53/100:ℝ)<∑j∈({0,1,4,5}:Finset ℕ),mass n 2 j:=by
 obtain ⟨a,b,c,d,e,f⟩:=numeric
 exact ((band _ _).eventually_const_lt a).and (((band _ _).eventually_const_lt b).and
   (((binomial_poisson_limit 1 2).eventually_const_lt c).and (((band _ _).eventually_const_lt d).and
   (((band _ _).eventually_const_lt e).and ((band _ _).eventually_const_lt f)))))
end SelfNormalized.MarkedCountBands
#print axioms SelfNormalized.MarkedCountBands.eventual_bands
