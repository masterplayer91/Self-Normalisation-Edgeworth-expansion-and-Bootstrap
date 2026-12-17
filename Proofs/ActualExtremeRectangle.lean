import AdmissibleMixture
namespace SelfNormalized.ActualExtremeRectangle
open MeasureTheory Set ProbabilityTheory Specification Experiments TwoTermProducts SharpArbitraryMarks
open MomentSeparation Student CountedSampling CountedTailExpansion
open scoped ENNReal NNReal
noncomputable section
variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

theorem scaled_cdf (n:ℕ) (μ:Measure ℝ) [IsProbabilityMeasure μ] {σ:ℝ} (hp:0<σ) (x:ℝ) :
 scalarMass n (μ.map (fun y=>y/σ)) (Iic x)=1-(tail (fun _:Fin n=>μ) x).toReal := by
 have m:Measurable (@selfRoot n):=by unfold selfRoot total sumsq;fun_prop
 have h:=measurePreserving_pi (fun _:Fin n=>μ) (fun _=>μ.map (fun y=>y/σ))
   (fun _=>((by fun_prop : Measurable (fun y:ℝ=>y/σ)).measurePreserving μ))
 have e:=h.measure_preimage (s:=selfRoot ⁻¹' Iic x) (m measurableSet_Iic).nullMeasurableSet
 have eq:(fun y:Fin n→ℝ=>fun i=>y i/σ) ⁻¹' (selfRoot ⁻¹' Iic x)= {y:Fin n→ℝ|x<Deletion.root y}ᶜ := by
   ext y;change selfRoot (fun i=>y i/σ)≤x ↔ ¬x<selfRoot y
   rw [SharpOneMark.scalar_scale hp,not_lt]
 unfold scalarMass
 rw [measureReal_def,←e,eq]
 change (Measure.pi fun _:Fin n=>μ).real _ = _
 rw [measureReal_compl (s:={y:Fin n→ℝ|x<Deletion.root y}) (measurableSet_lt measurable_const (show Measurable (@Deletion.root (Fin n) _) by unfold Deletion.root;fun_prop))]
 simp [tail,measureReal_def]

theorem cdf (n p:ℕ) (W:Weights I) (a:I→ℝ) {r σ:ℝ} (r0:0≤r) (r1:r≤1) (hσ:0<σ) (A x:ℝ) :
 rectangleMass (scaledRow p W a r A σ r0 r1) n (univ.pi (fun _:Fin p=>Iic x)) =
 (1-mixed n (scaled W a 1 A 1) ⟨1-r,sub_nonneg.mpr r1⟩ ⟨r,r0⟩ x)^p := by
 letI:=row_prob W a r0 r1 A σ
 letI:=row_prob W a r0 r1 A 1
 have raw : scaled W a r A 1=mu (markedLabel W r) (score a A):=by simp [scaled]
 letI : IsProbabilityMeasure (mu (markedLabel W r) (score a A)):=raw ▸ (row_prob W a r0 r1 A 1)
 rw [original_mass _ (fun _:Fin p=>scaled W a r A σ) rfl _ (fun _=>measurableSet_Iic)]
 simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
 rw [scaled,scaled_cdf _ _ hσ,←raw,AdmissibleMixture.scalar_split W a r0 r1]
 unfold mixed
 rw [ENNReal.ofReal_eq_coe_nnreal r0,ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr r1)]
end
end SelfNormalized.ActualExtremeRectangle
#print axioms SelfNormalized.ActualExtremeRectangle.cdf
