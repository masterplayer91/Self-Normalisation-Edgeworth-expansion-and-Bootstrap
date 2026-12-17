import MarkedRoot
open Real Filter Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.MarkedNoise
open MarkedRoot Occupancy EmpiricalCalibration
private def site {n : ℕ} (t : Fin n) (g : Fin n → ℝ) (i z : Fin n) : ℝ :=
  if i=t then g z else 1

private theorem avg_one_site {n : ℕ} (hn : 0<n) (t : Fin n) (g : Fin n → ℝ) :
    avg (fun r => g (r t)) = oneAvg g := by
  have joint (r:Draw n) : g (r t) = ∏ i, site t g i (r i) := by simp [site]
  simp_rw [joint,avg_independence]
  have I (i:Fin n) : oneAvg (site t g i) = if i=t then oneAvg g else 1 := by
    by_cases h:i=t <;> simp [site,oneAvg,h,show (n:ℝ)≠0 from by positivity]
  simp [I]

private theorem avg_two_sites {n : ℕ} (hn : 0<n) {t u : Fin n} (htu : t≠u)
    (f g : Fin n → ℝ) : avg (fun r => f (r t)*g (r u)) = oneAvg f*oneAvg g := by
  let h := fun i z => site t f i z * site u g i z
  have joint (r:Draw n) : f (r t)*g (r u) = ∏ i, h i (r i) := by
    simp only [h,prod_mul_distrib]; simp [site]
  simp_rw [joint,avg_independence]
  have one (i:Fin n) : oneAvg (h i) =
        (if i=t then oneAvg f else 1)*(if i=u then oneAvg g else 1) := by
    by_cases ht:i=t <;> by_cases hu:i=u <;>
      simp_all [site,oneAvg,h,show (n:ℝ)≠0 from by positivity]
  simp only [one,prod_mul_distrib]; simp

def energy {n:ℕ}(x:Fin n→ℝ):ℝ:=∑i,(x i)^2
def residual {n:ℕ}(g:Fin n→ℝ)(i:Fin n):ℝ:=g i-(∑j,g j)/n
theorem centered_zero {n:ℕ}[NeZero n](g:Fin n→ℝ):oneAvg (residual g)=0:=by
 simp [oneAvg,residual,sum_sub_distrib,nsmul_eq_mul,NeZero.ne n] <;> field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
theorem lower_energy {n:ℕ}[NeZero n](g:Fin n→ℝ):energy (residual g)≤energy g:=by
 let u:=(∑j,g j)/(n:ℝ)
 have eq:energy (residual g)=energy g-(n:ℝ)*u^2:=by
   have z:∀i,(residual g i)^2=(g i)^2-2*u*g i+u^2:=fun i=>by unfold residual u;ring
   unfold energy; simp only [z,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
   dsimp [u];field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)];ring
 rw [eq]; exact sub_le_self _ (by positivity)
theorem total_second {n:ℕ}[NeZero n](g:Fin n→ℝ):
 avg (fun r=>(∑i,resNoise g r i)^2)=energy (residual g):=by
 let f:=residual g
 have eq(r:Draw n):(∑i,resNoise g r i)^2=∑i,∑j,f (r i)*f (r j):=by
   rw [←sum_mul_sum,pow_two];rfl
 have pair(i j:Fin n):avg (fun r=>f (r i)*f (r j))=if i=j then oneAvg (fun v=>(f v)^2) else 0:=by
   by_cases e:i=j
   · subst j;simpa only [if_pos rfl,pow_two] using avg_one_site (NeZero.pos n) i (fun v=>f v*f v)
   · rw [if_neg e,avg_two_sites (NeZero.pos n) e]; change oneAvg (residual g)*oneAvg (residual g)=0;rw [centered_zero,zero_mul]
 simp only [eq,avg_fin_sum,pair,sum_ite_eq,Finset.mem_univ,if_true,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 unfold oneAvg energy;dsimp [f];field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
theorem energy_mean {n:ℕ}[NeZero n](g:Fin n→ℝ):
 avg (fun r=>energy (resNoise g r))=energy (residual g):=by
 unfold energy;rw [avg_fin_sum]
 have eq (i:Fin n):avg (fun r:Draw n=>(resNoise g r i)^2)=oneAvg (fun v=>(residual g v)^2):=
   avg_one_site (NeZero.pos n) i (fun v=>(residual g v)^2)
 simp only [eq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,oneAvg];field_simp [Nat.cast_ne_zero.mpr (NeZero.ne n)]
def good {n:ℕ}(g:Fin n→ℝ)(t:ℝ):Prop:=(∑i,g i)^2≤t ∧ energy g≤t
theorem bad_fraction {n:ℕ}[NeZero n](g:Fin n→ℝ){t:ℝ}(tp:0<t):
 freq (fun r:Draw n=>¬good (resNoise g r) t)≤2*energy g/t:=by
 let f:=fun r:Draw n=>if ¬good (resNoise g r) t then (1:ℝ) else 0
 have id:freq (fun r:Draw n=>¬good (resNoise g r) t)=avg f:=by
   unfold freq avg
   simp only [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
   congr 1
   apply sum_congr rfl;intro i _;by_cases h:good (resNoise g i) t <;> simp [f,h]
 rw [id,le_div_iff₀ tp,mul_comm,←avg_smul]
 have H:avg (fun r:Draw n=>t*f r)≤avg (fun r=>(∑i,resNoise g r i)^2+energy (resNoise g r)):=by
   apply avg_mono;intro r
   have en:0≤energy (resNoise g r):=sum_nonneg fun _ _=>sq_nonneg _
   dsimp [f];split_ifs with bad
   · rw [mul_zero];positivity
   · rw [mul_one];simp only [good,not_and_or,not_le] at bad
     rcases bad with a|a <;> linarith [sq_nonneg (∑i,resNoise g r i)]
 rw [avg_add,total_second,energy_mean] at H
 linarith [lower_energy g]
end SelfNormalized.MarkedNoise
#print axioms SelfNormalized.MarkedNoise.bad_fraction
