import SignedGaussianMark
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped BigOperators Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalMixtureLower
open Specification Experiments EmpiricalRankEvents EmpiricalContamination SignedGaussianMark MarkedBootstrapSeparation
def bern (u:ℝ)(hu:u≤1):Measure Bool:=(PMF.bernoulli (ENNReal.ofReal u) (by simpa using hu)).toMeasure
instance (u:ℝ)(hu:u≤1):IsProbabilityMeasure (bern u hu):=PMF.toMeasure.isProbabilityMeasure _
theorem prob (u:ℝ)(hu:u≤1)(u0:0≤u):(bern u hu).real {true}=u:=by
 simp [bern,measureReal_def,PMF.toMeasure_apply_singleton,PMF.bernoulli_apply,ENNReal.toReal_ofReal u0]
def P (A u:ℝ)(hu:u≤1):RowLaw 1:=mixtureRows (bern u hu) μ Y (Z A) ym (zm A)
theorem clean {n:ℕ}[NeZero n](A:ℝ)(j:Method){η a:ℝ}(ep:0<η)(eh:η≤1/2)(ha:a∈Icc η (1-η)):
 coverage (P A 0 (by norm_num)) (rule (n:=n) j η) a=
 fixedMass μ Y (Z A) {x:Rows n 1|rule j η x a} ∅:=by
 have h:=bootstrap_coverage_one_mark (n:=n) (bern 0 (by norm_num)) μ Y (Z A) ym (zm A) j ep eh ha
 dsimp only at h;rw [prob _ _ (by norm_num)] at h;simp only [zero_mul,sub_zero,zero_pow (by decide:2≠0),mul_zero,abs_nonpos_iff,sub_eq_zero] at h;exact h

theorem actual {q η:ℝ}(hq:2<q)(ep:0<η)(eh:η<1/2):
 ∃K c a:ℝ,1≤K ∧ 0<c ∧ a∈Icc η (1-η) ∧
 ∀ᶠ m:ℕ in atTop,let n:=m+1;let A:=K*sqrt n;let u:=K^(-q)*(n:ℝ)^(-q/2)
 ∃ hu:u≤1,∀j:Method,
 c*(n:ℝ)^(1-q/2)≤max |coverage (P A 0 (by norm_num)) (rule (n:=n) j η) a-a|
                       |coverage (P A u hu) (rule (n:=n) j η) a-a|:=by
 let a:=min (0.52:ℝ) ((1/2+(1-η))/2)
 have a0:(1/2:ℝ)<a:=lt_min (by norm_num) (by linarith)
 have au:a≤0.53:=(min_le_left ..).trans (by norm_num)
 have ha:a∈Icc η (1-η):=⟨eh.le.trans a0.le,(min_le_right ..).trans (by linarith)⟩
 let d:=(a-1/2)/4
 have dp:0<d:=by dsimp [d];linarith
 obtain ⟨K,k1,H⟩:=SignedGaussianMark.one ep eh.le (by linarith) au dp
 have kp:0<K:=lt_of_lt_of_le zero_lt_one k1
 let h:=K^(-q)
 have hp:0<h:=rpow_pos_of_pos kp _
 refine ⟨K,h*d/4,a,k1,by positivity,ha,?_⟩
 have nt:Tendsto (fun m:ℕ=>((m+1:ℕ):ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
 have lim:=((tendsto_rpow_neg_atTop (by linarith:0<q/2-1)).comp nt).const_mul h
 rw [mul_zero] at lim
 filter_upwards [H,lim.eventually_lt_const (show 0<min 1 (d/2) by positivity)] with m hm lm
 intro n A u
 have np:(0:ℝ)<n:=by dsimp [n];positivity
 have n1:(1:ℝ)≤n:=by exact_mod_cast (show 1≤n by dsimp [n];omega)
 have un:0<u:=by dsimp [u];positivity
 have id:(n:ℝ)*u=h*(n:ℝ)^(1-q/2):=by
   dsimp [u,h];rw [show 1-q/2=1+(-q/2) by ring,rpow_add np,rpow_one];ring
 have sm:(n:ℝ)*u<min 1 (d/2):=by rw [id];simpa only [neg_sub] using lm
 have small:=lt_of_lt_of_le sm (min_le_right ..)
 have sm1:=lt_of_lt_of_le sm (min_le_left ..)
 have hu:u≤1:=by nlinarith [mul_le_mul_of_nonneg_right n1 un.le]
 refine ⟨hu,?_⟩
 intro j
 let F:=fixedMass μ Y (Z A) {x:Rows n 1|rule j η x a}
 have F0:=clean (n:=n) A j ep eh.le ha
 change _=F ∅ at F0
 rw [F0,max_comm]
 by_cases near:|F ∅-a| <d
 · have sep:(n:ℝ)*d≤|∑i:Fin n,(F {i}-F ∅)|:=by
     have v(i:Fin n):F {i}-F ∅≤ -d:=by
       have g:=hm i j
       change F {i}≤1/2+d at g
       dsimp [d] at *;linarith [(abs_lt.mp near).1]
     have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>v i)
     simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_neg] at sum
     linarith [neg_le_abs (∑i:Fin n,(F {i}-F ∅))]
   have out:=pair (n:=n) (bern u hu) μ Y (Z A) ym (zm A) j ep eh.le ha (d:=d)
   dsimp only at out;rw [prob _ _ un.le] at out
   have bound:=out sep small.le
   rw [id] at bound
   convert bound using 1 <;> ring
 · apply le_trans _ (le_max_right ..)
   apply le_trans _ (le_of_not_gt near)
   have z:=mul_le_mul_of_nonneg_right sm1.le dp.le
   rw [id] at z;nlinarith only [z,dp]
end SelfNormalized.EmpiricalMixtureLower
#print axioms SelfNormalized.EmpiricalMixtureLower.actual
