import GaussianMixture

open MeasureTheory ProbabilityTheory Real Set Filter Metric
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.GrowingGaussian

def perturb {p:ℕ} (v:Fin p→ℝ) (j:Fin p) (t:ℝ) := Function.update v j (v j+t)
def ddWord {p:ℕ} (F:(Fin p→ℝ)→ℝ) : List (Fin p)→(Fin p→ℝ)→ℝ
  | [],v=>F v
  | j::w,v=>deriv (fun t=>ddWord F w (perturb v j t)) 0

def markedMixture {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (I:Fin p→Set ℝ) (Y:Fin p→Ω→ℝ) (a:Fin p→ℕ) (v:Fin p→ℝ) :=
    ∫x,derivProduct I a (fun i=>Y i x+v i) ∂μ

private theorem product_step {p:ℕ} (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (a:Fin p→ℕ) (j:Fin p) (y v:Fin p→ℝ) (t:ℝ) :
    HasDerivAt (fun u=>derivProduct I a (fun i=>y i+perturb v j u i))
      (derivProduct I (Function.update a j (a j+1)) (fun i=>y i+perturb v j t i)) t := by
  let C := ∏i∈Finset.univ.erase j,gd (I i) (a i) (y i+v i)
  have eq (b:Fin p→ℕ) (hb:∀ i,i≠j→b i=a i) (u:ℝ) :
      derivProduct I b (fun i=>y i+perturb v j u i)=C*gd (I j) (b j) (y j+(v j+u)) := by
    unfold derivProduct
    rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    congr 1
    · apply Finset.prod_congr rfl;intro i hit
      have hn: i≠j := (Finset.mem_erase.mp hit).1
      simp only [hb i hn,perturb,Function.update_of_ne hn]
    · simp [perturb]
  have A (u:ℝ) := eq a (fun _ _=>rfl) u
  have B:=eq (Function.update a j (a j+1)) (fun _ h=>Function.update_of_ne h _ _) t
  simp only [Function.update_self] at B
  simp_rw [A,B]
  have d0 : HasDerivAt (fun u:ℝ=>y j+(v j+u)) 1 t := by
    simpa using ((hasDerivAt_id t).const_add (v j)).const_add (y j)
  simpa only [mul_one] using ((gd_deriv (hi j) (a j) (y j+(v j+t))).comp t d0).const_mul C

theorem markedMixture_step {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i))
    (a:Fin p→ℕ) (j:Fin p) (v:Fin p→ℝ) :
    HasDerivAt (fun u=>markedMixture μ I Y a (perturb v j u))
      (markedMixture μ I Y (Function.update a j (a j+1)) v) 0 := by
  let b := Function.update a j (a j+1)
  let K (c:Fin p→ℕ) (u:ℝ) (x:Ω) := derivProduct I c (fun i=>Y i x+perturb v j u i)
  have hiK (c:Fin p→ℕ) (u:ℝ) : Integrable (K c u) μ :=
    derivProduct_integrable μ I hi c (fun i x=>Y i x+perturb v j u i) (fun i=>(me i).add_const _)
  have bp : ∀ᵐx ∂μ,∀u∈ball (0:ℝ) 1, ‖K b u x‖≤ ∏i,derivMajorant (b i) :=
    ae_of_all _ fun x u _=>by rw [Real.norm_eq_abs];exact derivProduct_bound I hi b _
  have hd : ∀ᵐ x ∂μ,∀u∈ball (0:ℝ) 1,HasDerivAt (fun z=>K a z x) (K b u x) u :=
    ae_of_all _ fun x u _=>product_step I hi a j (fun i=>Y i x) v u
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (F:=K a) (F':=K b)
    (by norm_num : (0:ℝ)<1) (Eventually.of_forall fun u=>(hiK a u).aestronglyMeasurable) (hiK a 0)
    (hiK b 0).aestronglyMeasurable bp (integrable_const _) hd).2
  have e : perturb v j 0=v := by simp [perturb]
  simpa only [markedMixture,K,b,e] using h

theorem mixture_word_derivative {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i))
    (w:List (Fin p)) :
    ddWord (markedMixture μ I Y (fun _=>0)) w = markedMixture μ I Y (fun i=>w.count i) := by
  induction w with
  | nil=>rfl
  | cons j w ih=>
    funext v
    change deriv (fun t:ℝ=>ddWord _ w (perturb v j t)) 0=_
    rw [ih,(markedMixture_step μ I hi Y me (fun i=>w.count i) j v).deriv]
    apply congrArg (fun a=>markedMixture μ I Y a v)
    funext i;by_cases he:i=j
    · subst i;simp [List.count_cons]
    · simp [List.count_cons,Function.update_of_ne he,Ne.symm he]

def canonicalWord {p:ℕ} (a:Fin p→ℕ) := (List.finRange p).flatMap (fun i=>List.replicate (a i) i)

theorem canonicalWord_count {p:ℕ} (a:Fin p→ℕ) (i:Fin p) : (canonicalWord a).count i=a i := by
  rw [canonicalWord,List.count_flatMap,←List.ofFn_eq_map,List.sum_ofFn]
  simp [List.count_replicate,Function.comp_apply]

def mixtureBox {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (I:Fin p→Set ℝ)
    (Y:Fin p→Ω→ℝ) (v:Fin p→ℝ) := ∫x,∏i,gMass (I i) (Y i x+v i) ∂μ

/-- Conditional Gaussian translation derivative bound at growing degree,
for any distribution of shifts, in homogeneous multi-index form. -/
theorem mixture_box_derivatives {p:ℕ} (hp:0<p) {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i)) (m:ℕ) :
    let L:=1+log p
    (∑v:Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
      |ddWord (mixtureBox μ I Y) (canonicalWord (fun i=>(v i:ℕ))) 0| *
        (∏i,taylorWeight (v i) (safeRadius L))) ≤
      sqrt (mixtureBox μ I Y 0)*exp 4 := by
  have e : mixtureBox μ I Y=markedMixture μ I Y (fun _=>0) := by
    funext v; simp only [mixtureBox,markedMixture,derivProduct,gd,iteratedDeriv_zero]
  have ec (a:Fin p→ℕ) : ddWord (mixtureBox μ I Y) (canonicalWord a) 0 =
      ∫x,derivProduct I a (fun i=>Y i x) ∂μ := by
    rw [e,mixture_word_derivative μ I hi Y me]
    simp [canonicalWord_count,markedMixture]
  simp_rw [ec]
  simpa [mixtureBox] using mixture_translation_budget hp μ I hi Y me m

end SelfNormalized.GrowingGaussian
