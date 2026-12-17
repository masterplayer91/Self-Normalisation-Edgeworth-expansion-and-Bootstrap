import PopulationScalar
import RetainedClipping
open MeasureTheory Real Set Filter
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.PhysicalTail
open SelfNormalized.Experiments SelfNormalized.Specification SelfNormalized.CutProjection SelfNormalized.ScalarMarked SelfNormalized.EndpointVariance SelfNormalized.FaceDeletion
def reflected {p:ℕ} (P:RowLaw p) :RowLaw p := P.map (measurable_neg (G:=Vec p)).aemeasurable

/-- Simultaneous numerator reflection preserves the complete model inputs at all
projection orders; the square frequencies are unaltered. -/
theorem reflected_assumptions {p k:ℕ} (P:RowLaw p) {q M b ρ:ℝ}
    (mo:momentBound P q M) (st:standardRows P) (gap:projectedGap P k b ρ) (sym:Bool)
    (third:sym=true → q≤4 ∧ ∀i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure (Vec p)))=0) :
    momentBound (reflected P) q M ∧ standardRows (reflected P) ∧ projectedGap (reflected P) k b ρ ∧
      (sym=true → q≤4 ∧ ∀i j l,(∫ x:Vec p,x i*x j*x l ∂(reflected P:Measure _))=0) := by
  have nm : Measurable (fun x:Vec p=> -x) := measurable_neg
  constructor
  · intro i
    have fm:Measurable (fun x:Vec p=>|x i|^q) := (measurable_pi_apply i).abs.pow_const q
    change Integrable (fun x:Vec p=>|x i|^q) ((P:Measure (Vec p)).map Neg.neg) ∧ (∫ x:Vec p,|x i|^q ∂((P:Measure (Vec p)).map Neg.neg))≤M
    rw [integrable_map_measure fm.aestronglyMeasurable nm.aemeasurable, integral_map nm.aemeasurable fm.aestronglyMeasurable]
    simpa [Function.comp_def] using mo i
  constructor
  · intro i
    have dm:Measurable (fun x:Vec p=>x i*x i):=(measurable_pi_apply i).mul (measurable_pi_apply i)
    change (∫ x:Vec p,x i ∂((P:Measure (Vec p)).map Neg.neg))=0 ∧ (∫ x:Vec p,x i*x i ∂((P:Measure (Vec p)).map Neg.neg))=1
    rw [integral_map nm.aemeasurable (measurable_pi_apply i).aestronglyMeasurable,integral_map nm.aemeasurable dm.aestronglyMeasurable]
    simp only [Pi.neg_apply,neg_mul_neg,integral_neg];simpa [correl] using st i
  constructor
  · intro J jn bound u v rad
    let phase:=fun (a w x:Vec p)=>Complex.exp (Complex.I*((∑ i∈J,(a i*(x i)+w i*((x i)^2-1))):ℝ))
    have pm : Measurable (phase u v) := by dsimp [phase];fun_prop
    change ‖∫ x:Vec p,phase u v x ∂((P:Measure (Vec p)).map Neg.neg)‖≤ρ
    rw [integral_map nm.aemeasurable pm.aestronglyMeasurable]
    have hf (x:Vec p):phase u v (-x)=phase (-u) v x := by simp [phase,mul_neg,neg_mul]
    simp_rw [hf]
    apply gap J jn bound (-u) v
    simpa using rad
  intro yes;obtain ⟨small,z⟩:=third yes
  refine ⟨small,?_⟩;intro i j l
  have dm:Measurable (fun x:Vec p=>x i*x j*x l):= ((measurable_pi_apply i).mul (measurable_pi_apply j)).mul (measurable_pi_apply l)
  change (∫ x:Vec p,x i*x j*x l ∂((P:Measure (Vec p)).map Neg.neg))=0
  rw [integral_map nm.aemeasurable dm.aestronglyMeasurable]
  simp [integral_neg,z i j l]

/-- Exact identity between the scalar iid experiment for a signed marginal of
the original row and the corresponding coordinate in the reflected joint row law. -/
theorem signed_marginal {p m:ℕ} (P:RowLaw p) (j:Fin p) (s:Bool) (τ t:ℝ) :
    let Q:=if s then reflected P else P
    upper ((P:Measure (Vec p)).map (col j s)) m (truncate τ) t=
      (array (Q:Measure (Vec p)) m).real {y|t≤Deletion.root (fun i=>truncate τ (y i j))} := by
  intro Q
  have eqm:(Q:Measure (Vec p)).map (fun x:Vec p=>x j)=(P:Measure (Vec p)).map (col j s) := by
    dsimp only [Q];cases s
    · rfl
    · change ((P:Measure (Vec p)).map Neg.neg).map (fun x:Vec p=>x j)=_
      rw [Measure.map_map (measurable_pi_apply j) measurable_neg];rfl
  have meas:MeasurableSet ({y:Fin m→ℝ|t≤Deletion.root (fun i=>truncate τ (y i))}) := by
    have cut:Measurable (truncate τ) := by unfold truncate;exact measurable_id.ite (measurableSet_le measurable_id.abs measurable_const) measurable_const
    exact measurableSet_le measurable_const (Deletion.measurable_root.comp (measurable_pi_lambda _ fun i=>cut.comp (measurable_pi_apply i)))
  let cm:=fun x:Vec p=>x j
  have e:=measurePreserving_pi (fun _:Fin m=>(Q:Measure (Vec p))) (fun _=>(Q:Measure (Vec p)).map cm)
        (fun _=>(measurable_pi_apply j).measurePreserving (Q:Measure (Vec p)))
  have z:=e.measureReal_preimage meas.nullMeasurableSet
  unfold upper Deletion.iid;rw [←eqm];exact z.symm
end SelfNormalized.PhysicalTail
end
