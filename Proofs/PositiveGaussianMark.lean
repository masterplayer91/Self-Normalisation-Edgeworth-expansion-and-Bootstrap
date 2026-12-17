import MarkedRejection
import GaussianMarkNoise
namespace SelfNormalized.PositiveGaussianMark
open Real Finset Filter MeasureTheory Occupancy Experiments MarkedRoot MarkedNoise EmpiricalRankEvents
open scoped Topology
noncomputable section
theorem probability {η a ε:ℝ}(ep:0<η)(eu:η≤1/2)(ap:0<a)(au:a≤0.53)(εp:0<ε):
 ∃K:ℝ,1≤K ∧ ∀ᶠ m:ℕ in atTop,let n:=m+1
 ∀(i:Fin n)(j:Method),(gaussianColumn n).real
 {g|rule j η (sample g {i} (K*sqrt n) 0) a}≤ε:=by
 let B:=max 1 (2/ε)
 have bp:0<B:=lt_of_lt_of_le zero_lt_one (le_max_left ..)
 have cost:2/B≤ε:=(div_le_iff₀ bp).mpr (by have h:2/ε≤B:=le_max_right ..;have z:=(div_le_iff₀ εp).mp h;linarith [mul_comm B ε])
 let K:=1000000*sqrt B
 have kp:1≤K:=by dsimp [K];have h:1≤sqrt B:=one_le_sqrt.mpr (le_max_left ..);linarith
 refine ⟨K,kp,?_⟩
 filter_upwards [MarkedRejection.all_rules ep eu ap au,eventually_ge_atTop 4000000] with m h big
 intro n i j
 have np:0<(n:ℝ):=by dsimp [n];positivity
 let t:=B*n
 have tp:0<t:=mul_pos bp np
 have Apos:0<K*sqrt n:=by positivity
 have pr:1000000*t≤(0.001*(K*sqrt n))^2:=by dsimp [K,t];rw [mul_pow,mul_pow,mul_pow,sq_sqrt np.le,sq_sqrt bp.le];norm_num;linarith
 have sh:sqrt n*(2/n)≤0.001:=by
   have w:(4000000:ℝ)≤n:=by exact_mod_cast (show 4000000≤n by dsimp [n];omega)
   have sq:=sq_sqrt np.le
   have z:2000≤sqrt n:=by nlinarith [sqrt_nonneg (n:ℝ)]
   rw [←mul_div_assoc,div_le_iff₀ np];nlinarith [mul_nonneg (sqrt_nonneg (n:ℝ)) (sub_nonneg.mpr z)]
 have ev:{g|rule j η (sample g {i} (K*sqrt n) 0) a}⊆{g|¬good g t}:=by
   intro g accept ok
   exact h g {i} _ t (1000*t) (1000000*t) (by simp) Apos tp (by positivity) (by positivity)
     (by linarith) (by linarith) pr ((div_le_iff₀ (by positivity)).mpr (by linarith))
     ((div_le_iff₀ (by positivity)).mpr (by linarith)) sh ok j accept
 refine (measureReal_mono ev).trans ((GaussianMarkNoise.bad tp).trans ?_)
 dsimp [t]; rwa [show 2*(n:ℝ)/(B*n)=2/B by field_simp;ring]
end
end SelfNormalized.PositiveGaussianMark
#print axioms SelfNormalized.PositiveGaussianMark.probability
