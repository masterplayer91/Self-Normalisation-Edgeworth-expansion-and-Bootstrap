import FiniteSymbol

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.OperatorCylinder
open ProjectionDisk Specification

def familyWord {p n} (w:Fin n→List (Slot p)) := (List.ofFn w).flatten

theorem familyWord_eval {p n} (w:Fin n→List (Slot p)) (z b:Plane p) :
    wordEval z b (familyWord w)=∏i,wordEval z b (w i) := by
  induction n with
  | zero=>simp [familyWord,wordEval]
  | succ n ih=>rw [Fin.prod_univ_succ];simpa [familyWord,List.ofFn_succ,wordEval_append] using
                 congrArg (fun x=>wordEval z b (w 0)*x) (ih (fun i=>w i.succ))

theorem familyWord_scatter {p n} (w:Fin n→List (Slot p)) :
    (scatterWord (familyWord w)).length=∑i,(scatterWord (w i)).length := by
  induction n with
  | zero=>simp [familyWord,scatterWord]
  | succ n ih=>rw [Fin.sum_univ_succ];simpa [familyWord,List.ofFn_succ,scatterWord] using
       congrArg (fun x=>(scatterWord (w 0)).length+x) (ih (fun i=>w i.succ))

def powerTerm {p:ℕ} {Ω ι:Type*} [Fintype ι] (u:ι→Ω→ℝ) (w:ι→List (Slot p)) (z b:Plane p) (x:Ω) :=
  ∑i,(u i x:ℂ)*wordEval z b (w i)

def powerWeight {Ω ι:Type*} {a:ℕ} (u:ι→Ω→ℝ) (e:Fin a→ι) (x:Ω) : ℝ := ∏j,u (e j) x

theorem powerTerm_pow {p:ℕ} {Ω ι:Type*} [Fintype ι] (u:ι→Ω→ℝ) (w:ι→List (Slot p)) (z b:Plane p)
    (x:Ω) (a:ℕ) :
    (powerTerm u w z b x)^a =
      ∑ e:Fin a→ι,(powerWeight u e x:ℂ)*wordEval z b (familyWord (fun j=>w (e j))) := by
  rw [show (powerTerm u w z b x)^a = ∏ _i:Fin a,powerTerm u w z b x by simp]
  unfold powerTerm
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl;intro e _
  rw [Finset.prod_mul_distrib,familyWord_eval]
  simp [powerWeight,Complex.ofReal_prod]

def sampleArrayWord {p a b:ℕ} {ι κ:Type*} (u:ι→List (Slot p)) (v:κ→List (Slot p))
    (e:(Fin a→ι)×(Fin b→κ)) :=
  familyWord (fun j=>u (e.1 j)) ++ familyWord (fun j=>v (e.2 j))

def sampleArrayCoef {Ω ι κ:Type*} [MeasurableSpace Ω] {a b:ℕ} (μ:Measure Ω)
    (U:ι→Ω→ℝ) (V:κ→Ω→ℝ) (e:(Fin a→ι)×(Fin b→κ)) : ℝ :=
    (∫x,powerWeight U e.1 x * powerWeight V e.2 x ∂μ)/a.factorial/b.factorial

theorem powerWeight_meas {Ω ι:Type*} [MeasurableSpace Ω] (u:ι→Ω→ℝ) (hu:∀i,Measurable (u i))
    {a:ℕ} (e:Fin a→ι) : Measurable (powerWeight u e) :=
    Finset.measurable_prod _ (fun i _=>hu _)
theorem powerWeight_bound {Ω ι:Type*} (u:ι→Ω→ℝ) {K:ℝ} (hb:∀i x,‖u i x‖≤K)
    {a:ℕ} (e:Fin a→ι) (x:Ω) : ‖powerWeight u e x‖≤K^a := by
  rw [powerWeight,norm_prod]
  simpa using (Finset.prod_le_prod (s:=Finset.univ) (fun (i:Fin a) _=>norm_nonneg (u (e i) x)) (fun i _=>hb (e i) x))

/-- The real list of moments belongs to the sample itself.  This polynomial
identity holds simultaneously at all complex frequencies and all source values. -/
theorem sample_array_expansion {p a b:ℕ} {Ω ι κ:Type*} [MeasurableSpace Ω] [Fintype ι] [Fintype κ]
    (μ:Measure Ω) [IsFiniteMeasure μ]
    (U:ι→Ω→ℝ) (V:κ→Ω→ℝ) (u:ι→List (Slot p)) (v:κ→List (Slot p))
    (hu:∀i,Measurable (U i)) (hv:∀i,Measurable (V i)) (K:ℝ) (hk:0≤K)
    (bu:∀i x,‖U i x‖≤K) (bv:∀i x,‖V i x‖≤K) (z src:Plane p) :
    (∫ x,(powerTerm U u z src x)^a/a.factorial*((powerTerm V v z src x)^b/b.factorial) ∂μ) =
       ∑ e:(Fin a→ι)×(Fin b→κ),(sampleArrayCoef μ U V e:ℂ)*wordEval z src (sampleArrayWord u v e) := by
  classical
  let h := fun (e:(Fin a→ι)×(Fin b→κ)) x=>(powerWeight U e.1 x *powerWeight V e.2 x:ℝ)
  let g := fun (e:(Fin a→ι)×(Fin b→κ))=>wordEval z src (sampleArrayWord u v e)/(a.factorial:ℂ)/b.factorial
  have hi (e:(Fin a→ι)×(Fin b→κ)) : Integrable (h e) μ := by
    apply (integrable_const (μ:=μ) (K^a*K^b)).mono' ((powerWeight_meas U hu e.1).mul (powerWeight_meas V hv e.2)).aestronglyMeasurable
    filter_upwards with x
    exact (norm_mul ..).le.trans (mul_le_mul (powerWeight_bound U bu e.1 x) (powerWeight_bound V bv e.2 x) (norm_nonneg _) (by positivity))
  have P (x:Ω) :
      (powerTerm U u z src x)^a/a.factorial*((powerTerm V v z src x)^b/b.factorial) =
       ∑ e:(Fin a→ι)×(Fin b→κ),g e*(h e x:ℂ) := by
    rw [powerTerm_pow,powerTerm_pow,Fintype.sum_prod_type]
    simp only [g,h,sampleArrayWord,wordEval_append,Complex.ofReal_mul,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _;ring
  simp_rw [P]
  rw [integral_finset_sum _ (fun e _=>(hi e).ofReal.const_mul _)]
  apply Finset.sum_congr rfl;intro e _
  rw [integral_const_mul,integral_complex_ofReal];unfold g h sampleArrayCoef
  push_cast;ring

end SelfNormalized.OperatorCylinder
