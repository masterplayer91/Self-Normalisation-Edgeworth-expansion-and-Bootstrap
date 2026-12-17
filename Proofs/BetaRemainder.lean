import BetaPopulation
namespace SelfNormalized.BetaRemainder
open MeasureTheory ProbabilityTheory Set Real Specification Experiments BetaPopulation Beta23Law Cramer WildFitted PositiveScalar
noncomputable section

theorem gap : ∃c:ℝ,0<c ∧ ∀ p m:ℕ,projectedGap (row p) m 1 (exp (-c)) := by
 obtain ⟨c,cp,g⟩:=cubic_uniform_gap scalar ac
 refine ⟨c/2,by positivity,?_⟩
 intro p m J _ _ u v freq
 classical
 let U:=fun i=>if i∈J then u i else 0
 let V:=fun i=>if i∈J then v i else 0
 have sump (f:Fin p→ℝ):(∑i:Fin p,if i∈J then f i else 0)=∑i∈J,f i:=by
   rw [←Finset.sum_filter];congr 1;ext;simp
 have size:1≤∑i,(U i^2+V i^2):=by
   have h(i):U i^2+V i^2=if i∈J then u i^2+v i^2 else 0:=by by_cases t:i∈J <;> simp [U,V,t]
   simp_rw [h,sump];simpa using freq
 let f:=fun (i:Fin p) (x:ℝ)=>U i*x+V i*(x^2-1)
 have localGap(i):c/2*min 1 (U i^2+V i^2)≤1-‖phi scalar (f i)‖:=by
   let phase:=cubicPhase (U i) (V i) 0
   have h:=g (U i) (V i) 0
   simp only [zero_pow (by decide:2≠0),add_zero] at h
   have eq:phi scalar (f i)=Complex.exp (((-V i:ℝ):ℂ)*Complex.I)*phi scalar phase:=by
     unfold phi
     rw [←integral_const_mul]
     apply integral_congr_ae
     refine ae_of_all _ fun y=>?_
     dsimp only;rw [←Complex.exp_add];congr 1
     unfold f phase cubicPhase;push_cast;ring
   rw [eq,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]
   nlinarith [sq_nonneg (1-‖phi scalar phase‖)]
 have H:=independent_projection_gap (fun _:Fin p=>scalar) f U V (by positivity : 0≤c/2) localGap size
 apply H.trans_eq' ?_
 congr 1
 unfold phi
 apply integral_congr_ae
 refine ae_of_all _ fun x=>?_
 have h(i):f i (x i)=if i∈J then u i*x i+v i*(x i^2-1) else 0:=by by_cases t:i∈J <;> simp [f,U,V,t]
 simp only [h,sump,mul_comm Complex.I]

/-- The analytic approximation by the actual first omitted beta coefficient,
with constants independent of sample size, dimension, and rectangle. -/
theorem actual (s:ℕ) (ss:2≤s):
 ∃C:ℝ,0<C ∧ ∀(n p:ℕ),0<n→0<p→∀ B,isRectangle B →
 |(rectangleMass (row p) n B - expansion (row p) gaussianIdentity B s n)-
   ((sqrt n)⁻¹)^s*signedCoefficient (row p) gaussianIdentity B (s+1) s| ≤ C*(wScale n p)^(s+1) := by
 obtain ⟨c,cp,g⟩:=gap
 obtain ⟨C,S,pc,_,H⟩:=FirstOmittedTerm.remainder s ss (M:=(3:ℝ)^((s:ℝ)+4)) (κ:=1) (K:=1) (b:=1) (ρ:=exp (-c))
   (by positivity) (by norm_num) (by norm_num) (by norm_num) (exp_pos _).le (exp_lt_one_iff.mpr (by linarith))
 refine ⟨C,pc,?_⟩
 intro n p hn hp B rect
 obtain ⟨std,sp,fac⟩:=geometry p
 exact H n p hn hp (row p) _ std (moment p (by positivity)) sp fac (g p _) B rect
end
end SelfNormalized.BetaRemainder
#print axioms SelfNormalized.BetaRemainder.actual
