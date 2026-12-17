import MarkedCountBands
namespace SelfNormalized.MarkedScoreBands
open Real Finset Experiments MarkedRoot MarkedNoise
noncomputable section
/-- Asymmetric intervals retain strict margins when comparing the original,
outer and inner roots. An omitted positive spike has a negative root. -/
def bounds (k l:ℕ)(z:ℝ):Prop:=
 (k=0 ∧ l=1 → 0.85<z) ∧
 (k=1 ∧ l=0 → z< -2) ∧
 (k=1 ∧ l=1 → |z| <0.1) ∧
 (k=1 ∧ l=2 → 0.2<z ∧ z<0.8) ∧
 (k=2 ∧ l=0 → z< -2) ∧
 (k=2 ∧ l=1 → z< -0.8) ∧
 (k=2 ∧ (l=4 ∨ l=5) → 0.8<z)
theorem score {k l:ℕ}{v d:ℝ}(num:|v-((l:ℝ)-k)| ≤0.001)
 (den:|d-sqrt l| ≤0.002)(dp:0<d): bounds k l (v/d):=by
 have h2:sqrt 2<1.42:=by nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ))]
 have l2:1.4<sqrt 2:=by nlinarith [sq_sqrt (by norm_num:0≤(2:ℝ)),sqrt_nonneg 2]
 have h5:sqrt 5<2.24:=by nlinarith [sq_sqrt (by norm_num:0≤(5:ℝ))]
 have h4:sqrt 4=2:=by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]
 obtain ⟨n1,n2⟩:=abs_le.mp num;obtain ⟨d1,d2⟩:=abs_le.mp den
 unfold bounds
 refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rintro ⟨rfl,t⟩
 all_goals try (rcases t with rfl|rfl)
 all_goals try subst l
 all_goals norm_num [h4] at n1 n2 d1 d2
 all_goals simp only [abs_lt,div_lt_iff₀ dp,lt_div_iff₀ dp]
 all_goals first | constructor <;> linarith | linarith

theorem table_score {n:ℕ}[NeZero n](g:Fin n→ℝ)(S:Finset (Fin n))(A:ℝ)(k:ℕ)
 (ap:0<A)(noise:|∑i,g i| ≤0.001*A)(energy:norm₂ g≤0.001*A)
 (shift:sqrt n*((k:ℝ)/n)≤0.001):
 bounds k S.card (component (sample g S A ((k:ℝ)/n)) 0):=by
 let X:=sample g S A ((k:ℝ)/n)
 let V:=(∑i,X i 0)/A
 let D:=columnNorm X 0/A
 have nz:(n:ℝ)≠0:=Nat.cast_ne_zero.mpr (NeZero.ne n)
 have v:|V-((S.card:ℝ)-k)| ≤0.001:=by
   dsimp [V,X];rw [numerator,mul_div_cancel₀ _ nz]
   have id:((∑i,g i)+A*((S.card:ℝ)-k))/A-((S.card:ℝ)-k)=(∑i,g i)/A:=by field_simp <;> ring
   rwa [id,abs_div,abs_of_pos ap,div_le_iff₀ ap]
 have d:|D-sqrt S.card| ≤0.002:=by
   have h:=denominator g S A ((k:ℝ)/n)
   rw [abs_of_pos ap,abs_of_nonneg (mul_nonneg ap.le (by positivity))] at h
   unfold D;rw [div_sub' ap.ne',abs_div,abs_of_pos ap,div_le_iff₀ ap]
   change |columnNorm X 0-A*sqrt S.card| ≤_ at h
   linarith only [h,energy,mul_le_mul_of_nonneg_left shift ap.le,
    show sqrt n*(A*((k:ℝ)/n))=A*(sqrt n*((k:ℝ)/n)) by ring]
 by_cases h:D=0
 · have z:columnNorm X 0=0:=(div_eq_zero_iff.mp h).resolve_right ap.ne'
   have zero:∀i,X i 0=0:=by
     have w:∑i,(X i 0)^2=0:=by rw [←square₂ (fun i=>X i 0)];change (columnNorm X 0)^2=0;rw [z];norm_num
     intro i
     have ne:=(Finset.sum_eq_zero_iff_of_nonneg (fun i _=>sq_nonneg (X i 0))).mp w i (mem_univ i)
     nlinarith
   have vz:V=0:=by simp [V,zero]
   have l0:S.card=0:=by
     by_contra a
     have lo:1≤sqrt S.card:=by exact (Real.one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr a)))
     rw [h,zero_sub,abs_neg,abs_of_nonneg (sqrt_nonneg _)] at d;linarith
   have k0:k=0:=by
     by_contra a
     have lo:(1:ℝ)≤k:=by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr a)
     rw [vz,l0] at v;simp only [Nat.cast_zero,zero_sub,neg_neg,Nat.abs_cast] at v;linarith
   simp [bounds,l0,k0]
 · have dp:0<D:=lt_of_le_of_ne (div_nonneg (sqrt_nonneg _) ap.le) (Ne.symm h)
   simpa only [V,D,div_div_div_cancel_right₀ ap.ne',component,X] using score v d dp
end
end SelfNormalized.MarkedScoreBands
#print axioms SelfNormalized.MarkedScoreBands.table_score
