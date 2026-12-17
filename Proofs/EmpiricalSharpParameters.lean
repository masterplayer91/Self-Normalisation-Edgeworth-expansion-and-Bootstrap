import EmpiricalMixtureLower
open Real MeasureTheory Filter Set
open scoped BigOperators Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalSharpParameters
open Experiments Specification EmpiricalRankEvents
theorem params {K q:ℝ} (k1:1≤K)(hq:2<q){n:ℕ}(n2:2≤n):
 let A:=K*sqrt n
 let u:=K^(-q)*(n:ℝ)^(-q/2)
 1≤A ∧ 0≤u ∧ u≤1/2 ∧ u*A^q≤1:=by
 intro A u
 have kp:0<K:=by linarith
 have n1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by omega)
 have np:(0:ℝ)<n:=by linarith
 have h2:(2:ℝ)≤n:=by exact_mod_cast n2
 have a1:1≤A:=by dsimp [A];exact one_le_mul_of_one_le_of_one_le k1 (by simpa using sqrt_le_sqrt n1)
 have eq:u*A^q=1:=by
   dsimp [u,A];rw [mul_rpow kp.le (sqrt_nonneg _),sqrt_eq_rpow,←rpow_mul np.le]
   calc K^(-q)*(n:ℝ)^(-q/2)*(K^q*(n:ℝ)^((1/2:ℝ)*q))
       = (K^(-q)*K^q)*((n:ℝ)^(-q/2)*(n:ℝ)^((1/2:ℝ)*q)):=by ring
      _ = 1:=by rw [←rpow_add kp,←rpow_add np,neg_add_cancel,show -q/2+1/2*q=0 by ring];simp
 have un:0≤u:=by dsimp [u];positivity
 have bound:u≤1/(n:ℝ):=by
   dsimp [u]
   have kl:K^(-q)≤1:=rpow_le_one_of_one_le_of_nonpos k1 (by linarith)
   have nl:(n:ℝ)^(-q/2)≤(n:ℝ)^(-1:ℝ):=rpow_le_rpow_of_exponent_le n1 (by linarith)
   calc _ ≤ 1*(n:ℝ)^(-1:ℝ):=mul_le_mul kl nl (by positivity) zero_le_one
        _ = _:=by simp [one_div,rpow_neg_one]
 exact ⟨a1,un,bound.trans (one_div_le_one_div_of_le (by norm_num) h2),eq.le⟩

theorem point_le_error {n p:ℕ}(P:RowLaw p)(accept:Rows n p→ℝ→Prop){η a:ℝ}(ep:0≤η)(ha:a∈Icc η (1-η)):
 |coverage P accept a-a|≤uniformError P accept η:=by
 letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
 letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
 have bound (b:ℝ)(hb:b∈Icc η (1-η)):|coverage P accept b-b|≤1:=by
   have v:coverage P accept b≤1:=by
     unfold coverage;exact measureReal_le_one
   have w:0≤coverage P accept b:=ENNReal.toReal_nonneg
   exact abs_le.mpr ⟨by linarith [hb.2],by linarith [hb.1]⟩
 exact le_csSup ⟨1,by rintro _ ⟨b,hb,rfl⟩;exact bound b hb⟩ ⟨a,ha,rfl⟩
end SelfNormalized.EmpiricalSharpParameters
