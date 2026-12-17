import GaussianPolynomialGap
import AdmissibleMixture
open MeasureTheory Real ProbabilityTheory Set Finset
open scoped ENNReal BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalScalarGap
open Specification Experiments SharpArbitraryMarks Occupancy GaussianPolynomialGap Cramer
def idx {d:ℕ}(j:Fin d):Fin 1→Fin (d+1):=fun _=>j.succ
private theorem inj {d:ℕ}:Function.Injective (@idx d):=fun _ _ h=>Fin.succ_injective _ (congrFun h 0)
private theorem indices (d:ℕ):liftIndices 1 d=Finset.univ.image idx:=by
 classical
 ext e
 constructor
 · intro h
   have h0:1≤(e 0).val:=by simpa [liftIndices,Fin.sum_univ_one] using (mem_filter.mp h).2.1
   let j:Fin d:=⟨(e 0).val-1,by have := (e 0).isLt; omega⟩
   have hj:e 0=j.succ:=Fin.ext (by dsimp [j];omega)
   apply mem_image.mpr
   refine ⟨j,mem_univ _,?_⟩
   funext i;rw [Subsingleton.elim i 0];exact hj.symm
 · intro h
   obtain ⟨j,_,rfl⟩:=mem_image.mp h
   simp [liftIndices,idx,Fin.sum_univ_one];omega
theorem common (d:ℕ)(dp:0<d):∃ b:ℝ,0<b ∧ ∀(P:RowLaw 1)(r A:ℝ), 0 ≤ r → r ≤ 1/2 →
  (P:Measure (Vec 1)).map (fun x=>x 0)=component r A 1→liftGap P d b (3/4):=by
 classical
 obtain ⟨b,bp,H⟩:=far d dp
 refine ⟨b,bp,?_⟩
 intro P r A r0 r1 ev t high
 let a:=fun j:Fin d=>t (idx j)
 rw [indices,Finset.sum_image (fun _ _ _ _ h=>inj h)] at high
 have gc:=H a high
 let F:=fun x:ℝ=>Complex.exp (((phase a x):ℂ)*Complex.I)
 have fm:Measurable F:=by dsimp [F,phase];fun_prop
 have fn(x:ℝ):‖F x‖=1:=by simp [F,Complex.norm_exp]
 have fi (μ:Measure ℝ)[IsFiniteMeasure μ]:Integrable F μ:=
   (integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable (Filter.Eventually.of_forall fun x=>(fn x).le)
 have transform:
   (∫x,Complex.exp (Complex.I*((∑e∈liftIndices 1 d,t e*∏j,(x j)^(e j:ℕ)):ℝ)) ∂(P:Measure (Vec 1)))=
   ∫x,F x ∂component r A 1:=by
   rw [←ev,integral_map (measurable_pi_apply (0:Fin 1)).aemeasurable fm.aestronglyMeasurable]
   apply integral_congr_ae;refine ae_of_all _ fun x=>?_
   dsimp only
   rw [indices,Finset.sum_image (fun _ _ _ _ h=>inj h)]
   simp [F,phase,a,idx,Fin.prod_univ_one,mul_comm Complex.I]
 rw [transform,AdmissibleMixture.components r0]
 letI:=comp_prob (r:=1) (by norm_num) (by norm_num) A 1
 rw [integral_add_measure ((fi _).smul_measure ENNReal.ofReal_ne_top) ((fi _).smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure]
 have unit:‖∫x,F x ∂component 1 A 1‖≤1:=by
   simpa using norm_integral_le_of_norm_le_const (μ:=component 1 A 1) (Filter.Eventually.of_forall fun x=>(fn x).le)
 change ‖∫x,F x ∂N01‖≤1/2 at gc
 apply (norm_add_le _ _).trans
 rw [norm_smul,norm_smul,ENNReal.toReal_ofReal r0,ENNReal.toReal_ofReal (by linarith:0≤1-r),Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg r0,abs_of_nonneg (by linarith:0≤1-r)]
 nlinarith only [mul_le_mul_of_nonneg_left unit r0,mul_le_mul_of_nonneg_left gc (by linarith:0≤1-r),r1]
theorem commonFour : ∃ b:ℝ,0<b ∧ ∀ (d:ℕ), 0<d → d≤4 →
    ∀(P:RowLaw 1)(r A:ℝ), 0≤r → r≤1/2 →
    (P:Measure (Vec 1)).map (fun x=>x 0)=component r A 1 → liftGap P d b (3/4):=by
 classical
 choose B pos H using fun j:Fin 4=>common (j.val+1) (Nat.succ_pos _)
 let b:=∑j:Fin 4,B j
 have lower (j:Fin 4):B j≤b:=Finset.single_le_sum (fun i _=>(pos i).le) (Finset.mem_univ j)
 refine ⟨b,(pos 0).trans_le (lower 0),?_⟩
 intro d dp du P r A r0 r1 eq
 let j:Fin 4:=⟨d-1,by omega⟩
 have dj:j.val+1=d:=by dsimp [j];omega
 have g:=H j P r A r0 r1 eq
 rw [dj] at g
 intro t hi
 exact g t ((pow_le_pow_left₀ (pos j).le (lower j) 2).trans hi)
end SelfNormalized.EmpiricalScalarGap
#print axioms SelfNormalized.EmpiricalScalarGap.common
