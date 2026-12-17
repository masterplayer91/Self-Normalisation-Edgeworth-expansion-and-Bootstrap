import FittedBlockProbability
open MeasureTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E]

theorem scalar_face_lip (μ:Measure E)(f:E→E)(q:E→L[ℝ]ℝ)(v:E)(vp:‖v‖≤1)(qv:q v=1)(C:ℝ)
    (regular:∀u:ℝ,let H:=fun s:E=>μ.real {x|q (f x+s)≤u}
        ContDiff ℝ 1 H ∧ ∀s,‖iteratedFDeriv ℝ 1 H s‖≤C):
    ∀u t:ℝ,|μ.real {x|q (f x)≤u}-μ.real {x|q (f x)≤t}|≤(max C 0)*|u-t|:=by
  intro u t
  let H:=fun s:E=>μ.real {x|q (f x+s)≤t}
  let K:ℝ≥0:=⟨max C 0,le_max_right ..⟩
  have h1:=regular t
  have b(y:E):‖fderiv ℝ H y‖≤K:=by
    have c:=h1.2 y
    change ‖iteratedFDeriv ℝ (0+1) H y‖≤C at c
    rw [←norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero] at c
    exact c.trans (le_max_left _ _)
  have hl:LipschitzWith K H:=lipschitzWith_of_nnnorm_fderiv_le (h1.1.differentiable (by norm_num)) (fun y=>by exact_mod_cast b y)
  have e0:H 0=μ.real {x|q (f x)≤t}:=by simp [H]
  have e:H ((t-u) • v)=μ.real {x|q (f x)≤u}:=by
    dsimp only [H];congr 1;ext x;change q (f x+(t-u) • v)≤t ↔ _
    rw [map_add,map_smul,qv,smul_eq_mul,mul_one];change _↔ q (f x)≤u;constructor <;> intro hc <;> linarith
  rw [←e,←e0,←Real.dist_eq]
  apply (hl.dist_le_mul _ _).trans
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_sub_comm t u]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) vp) K.2

theorem difference_map (e:ℝ)(ep:2*|e|≤1):
    let A:=e • (ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E)
    ‖A‖≤1 ∧ (∀z,A (z,0)=e • z) ∧ ∀ y s,A (y+s,s)=e • y:=by
  intro A
  refine ⟨A.opNorm_le_bound zero_le_one (fun z=>?_),by simp [A],by simp [A]⟩
  change ‖e • (z.1-z.2)‖≤_
  rw [norm_smul,Real.norm_eq_abs,one_mul]
  have h:‖z.1-z.2‖≤2*‖z‖:=by
    apply (norm_sub_le ..).trans
    rw [Prod.norm_def];linarith [le_max_left ‖z.1‖ ‖z.2‖,le_max_right ‖z.1‖ ‖z.2‖]
  apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans
  nlinarith only [mul_le_mul_of_nonneg_right ep (norm_nonneg z)]
end SelfNormalized.EmpiricalOrdinary.AnyBand
