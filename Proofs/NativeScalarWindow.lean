import RelativeRowInput
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set Filter
open scoped BigOperators

theorem normalizedU {n:ℕ}(hn:0<n)(q:ℝ){h:ℝ}(h0:0<h):
    let r:=(sqrt (n:ℝ))⁻¹
    let τ:=(r*h)⁻¹
    (n:ℝ)*τ^(-q)=rowU q n*h^q:=by
  intro r τ
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have rp:0<r:=inv_pos.mpr (sqrt_pos.mpr np)
  have hr:r^q=(n:ℝ)^(-(q/2)):=by
    dsimp only [r]
    rw [inv_rpow (sqrt_nonneg _),←rpow_neg (sqrt_nonneg _),sqrt_eq_rpow,←rpow_mul np.le]
    congr 1;ring
  have u:(n:ℝ)*r^q=rowU q n:=by
    rw [hr,rowU,←rpow_neg np.le]
    calc _=(n:ℝ)^(1:ℝ)*(n:ℝ)^(-(q/2)):=by rw [rpow_one]
         _=_:=by rw [←rpow_add np];congr 1;ring
  have x:τ^(-q)=(r*h)^q:=by
    dsimp only [τ];rw [inv_rpow (mul_nonneg rp.le h0.le),rpow_neg (mul_nonneg rp.le h0.le),inv_inv]
  rw [x,mul_rpow rp.le h0.le,←mul_assoc,u]

theorem normalizedV {n:ℕ}(hn:0<n)(γ h:ℝ):
    (|γ| *(sqrt (n:ℝ))⁻¹*h^3)^2=rowV γ n*h^6:=by
  dsimp [rowV];rw [mul_pow,mul_pow,sq_abs,inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem rowInputOfNative {q M b ρ:ℝ}(q3:3≤q)(M0:0≤M)(native:nativeRelativeInput q M b ρ):
    ∃C c:ℝ,0<C ∧ 0<c ∧ rowRelativeInput q M b ρ C c:=by
  obtain ⟨η,B,ηp,bp,good⟩:=native
  obtain ⟨L,gL⟩:=eventually_atTop.1 good
  let t:=max 1 L
  let Γ:=1+M
  let c:=min (1/2:ℝ) (min (t^(-q)) (min η (η/Γ)))
  have Γp:0<Γ:=by dsimp [Γ];linarith
  have t1:1≤t:=le_max_left ..
  have tp:0<t:=by linarith
  have cp:0<c:=lt_min (by norm_num) (lt_min (rpow_pos_of_pos tp _) (lt_min ηp (div_pos ηp Γp)))
  have c1:c≤1/2:=min_le_left ..
  have ct:c≤t^(-q):=(min_le_right ..).trans (min_le_left ..)
  have cη:c≤η:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have cΓ:c≤η/Γ:=(min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  refine ⟨B,c,bp,cp,?_⟩
  intro n p hn P j weak x x0 mom std gap γ h r μ X uf cu
  have h1:1≤h:=by dsimp [h];linarith
  have hp:0<h:=by linarith
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have n1:1≤(n:ℝ):=by exact_mod_cast hn
  have rp:0<r:=inv_pos.mpr (sqrt_pos.mpr np)
  let τ:=(r*h)⁻¹
  have τp:0<τ:=inv_pos.mpr (mul_pos rp hp)
  have scale:r*h*τ=1:=mul_inv_cancel₀ (mul_pos rp hp).ne'
  have norm:(n:ℝ)*r^2=1:=by dsimp only [r];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have F:(n:ℝ)*τ^(-q)=rowU q n*h^q:=normalizedU hn q hp
  have floor:τ^(-q)≤n*τ^(-q):=by simpa using mul_le_mul_of_nonneg_right n1 (rpow_nonneg τp.le (-q))
  have τt:t≤τ:=(rpow_le_rpow_iff_of_neg τp tp (by linarith : -q<0)).1 (floor.trans (F ▸ uf.trans ct))
  have n2:2≤n:=by
    by_contra bad
    have e:n=1:=by omega
    subst n
    have hh:=uf.trans c1
    simp only [rowU,Nat.cast_one,Real.one_rpow,inv_one,one_mul] at hh
    linarith only [hh,one_le_rpow h1 (by linarith : 0≤q)]
  have gamma:|γ|≤Γ:=by
    have m:=((cubicMomentBound P q3 mom) j).2
    have e:=norm_integral_le_integral_norm (μ:=(P:Measure (Vec p))) (fun z:Vec p=>(z j)^3)
    simp only [Real.norm_eq_abs,abs_pow] at e
    simpa only [γ,Γ,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using e.trans
        (by simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast] using m)
  have skew:|γ| *r*h^3≤η:=by
    by_cases z:γ=0
    · simpa [z] using ηp.le
    have f:=cu z
    change 1/√(n:ℝ)*h^3≤c at f
    rw [one_div] at f
    calc _=|γ| *(r*h^3):=mul_assoc ..
         _≤Γ*c:=mul_le_mul gamma f (by positivity) Γp.le
         _≤η:=by simpa [mul_comm] using (le_div_iff₀ Γp).1 cΓ
  have result:=gL τ ((le_max_right ..).trans τt) P j r x h weak n2 norm rp x0 (max_le h1 (by dsimp [h];linarith))
    scale mom std gap (F ▸ uf.trans cη) skew
  change |_ - _ + γ*r*(1+2*x^2)*ScalarEdgeworth.density x/6|≤B*_*(_+(|γ| *r*h^3)^2) at result
  rw [F,show (|γ| *r*h^3)^2=rowV γ n*h^6 from normalizedV hn γ h] at result
  exact result

end SelfNormalized.IndependentExpansion
