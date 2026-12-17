import MarkedBootstrapSeparation
open Finset Set Real Filter
open scoped Topology BigOperators
noncomputable section
namespace SelfNormalized.MarkedRoot
open Experiments
def norm₂ {n:ℕ}(x:Fin n→ℝ):ℝ:=sqrt (∑i,(x i)^2)
theorem pos₂ {n:ℕ}(x:Fin n→ℝ):0≤norm₂ x:=sqrt_nonneg _
theorem square₂ {n:ℕ}(x:Fin n→ℝ):(norm₂ x)^2=∑i,(x i)^2:=sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
theorem triangle {n:ℕ}(x y:Fin n→ℝ):norm₂ (x+y)≤norm₂ x+norm₂ y:=by
 have c:=sum_mul_le_sqrt_mul_sqrt univ x y
 have sum:(∑i,(x i+y i)^2)=(∑i,(x i)^2)+2*(∑i,x i*y i)+(∑i,(y i)^2):=by
   rw [Finset.mul_sum,←sum_add_distrib,←sum_add_distrib];apply sum_congr rfl;intro i _;ring
 change (∑i,x i*y i)≤norm₂ x*norm₂ y at c
 have h:=square₂ (x+y);simp only [Pi.add_apply] at h
 nlinarith only [h,sum,square₂ x,square₂ y,c,pos₂ x,pos₂ y,pos₂ (x+y)]
theorem neg₂ {n:ℕ}(x:Fin n→ℝ):norm₂ (-x)=norm₂ x:=by simp [norm₂]
theorem diff₂ {n:ℕ}(x y:Fin n→ℝ):|norm₂ (x+y)-norm₂ x|≤norm₂ y:=by
 apply abs_le.mpr
 have h:=triangle (x+y) (-y)
 rw [add_neg_cancel_right,neg₂] at h
 exact ⟨by linarith,sub_le_iff_le_add'.mpr (triangle x y)⟩
def bit {n:ℕ}(S:Finset (Fin n))(i:Fin n):ℝ:=if i∈S then 1 else 0
def sample {n:ℕ}(g:Fin n→ℝ)(S:Finset (Fin n))(A c:ℝ):Rows n 1:=
 fun i _=>g i+A*(bit S i-c)
theorem sum_bit {n:ℕ}(S:Finset (Fin n)):(∑i,bit S i)=(S.card:ℝ):=by
 classical
 simp [bit]
theorem norm_bit {n:ℕ}(S:Finset (Fin n))(A:ℝ):norm₂ (fun i=>A*bit S i)=|A| *sqrt S.card:=by
 classical
 unfold norm₂
 simp [bit,sqrt_mul (sq_nonneg A),mul_comm,←Finset.mul_sum,Real.sqrt_sq_eq_abs]
theorem numerator {n:ℕ}(g:Fin n→ℝ)(S:Finset (Fin n))(A c:ℝ):
 (∑i,sample g S A c i 0)=(∑i,g i)+A*((S.card:ℝ)-n*c):=by
 unfold sample
 rw [sum_add_distrib,←mul_sum,sum_sub_distrib,sum_bit];simp
theorem denominator {n:ℕ}(g:Fin n→ℝ)(S:Finset (Fin n))(A c:ℝ):
 |columnNorm (sample g S A c) 0- |A| *sqrt S.card| ≤norm₂ g+sqrt n*|A*c|:=by
 let v:=fun _:Fin n=> -(A*c)
 have vn:norm₂ v=sqrt n*|A*c|:=by simp [v,norm₂,sqrt_mul (Nat.cast_nonneg n),Real.sqrt_sq_eq_abs]
 have eq:columnNorm (sample g S A c) 0=norm₂ ((fun i=>A*bit S i)+(g+v)):=by
   unfold columnNorm norm₂;congr 1;apply sum_congr rfl;intro i _;dsimp [sample,v];ring
 rw [eq,←norm_bit]
 exact (diff₂ _ _).trans ((triangle g v).trans_eq (by rw [vn]))
def hits {n:ℕ}(S:Finset (Fin n))(r:Fin n→Fin n):Finset (Fin n):=univ.filter (fun i=>r i∈S)
def resNoise {n:ℕ}(g:Fin n→ℝ)(r:Fin n→Fin n)(i:Fin n):ℝ:=g (r i)-(∑j,g j)/n
/-- Holds at either generation, including when the selected count is zero. -/
theorem resample {n:ℕ}[NeZero n](g:Fin n→ℝ)(S:Finset (Fin n))(A c:ℝ)(r:Fin n→Fin n):
 selected (sample g S A c) r=sample (resNoise g r) (hits S r) A ((S.card:ℝ)/n):=by
 funext i j
 change sample g S A c (r i) 0-(∑i,sample g S A c i 0)/n=_
 rw [numerator]
 simp only [sample,resNoise,bit,hits,mem_filter,mem_univ,true_and]
 have nz:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
 by_cases h:r i∈S <;> simp only [h,if_true,if_false] <;> field_simp <;> ring
end SelfNormalized.MarkedRoot
#print axioms SelfNormalized.MarkedRoot.denominator
#print axioms SelfNormalized.MarkedRoot.resample
