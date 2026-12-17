import CountedTailExpansion
namespace SelfNormalized.AdmissibleMixture
open MeasureTheory ProbabilityTheory MomentSeparation SharpArbitraryMarks
open scoped ENNReal
noncomputable section
variable {I:Type*} [Fintype I] [MeasurableSpace I] [DiscreteMeasurableSpace I]

theorem components {r:ℝ} (r0:0≤r) (A:ℝ) :
 component r A 1 = ENNReal.ofReal r • component 1 A 1 +
 ENNReal.ofReal (1-r) • gaussianReal 0 1 := by
 rw [ArbitraryDensity.scalar_mixture,ArbitraryDensity.scalar_mixture]
 have h:ENNReal.ofReal (r/2)=ENNReal.ofReal r*ENNReal.ofReal (1/2:ℝ):=by rw [←ENNReal.ofReal_mul r0];congr 1;ring
 have v:ArbitraryDensity.stdVar 1=1:=by ext;norm_num [ArbitraryDensity.stdVar]
 simp only [v,h,sub_self,ENNReal.ofReal_zero,zero_smul,zero_add,smul_add,smul_smul]
 simp only [add_assoc,add_left_comm,add_comm]

theorem scalar_split (W:Weights I) (a:I→ℝ) {r:ℝ} (r0:0≤r) (r1:r≤1) (A:ℝ):
 scaled W a r A 1=ENNReal.ofReal r • scaled W a 1 A 1+ ENNReal.ofReal (1-r) • gaussianReal 0 1 := by
 classical
 rw [mix_identity W a r0 r1,mix_identity W a (by norm_num : (0:ℝ)≤1) (by norm_num)]
 simp_rw [components r0,smul_add]
 rw [Finset.sum_add_distrib,Finset.smul_sum]
 congr 1
 · apply Finset.sum_congr rfl
   intro j _
   rw [smul_comm]
 · simp_rw [smul_smul]
   rw [←Finset.sum_smul,←Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _=>(W.positive i).le),W.total,ENNReal.ofReal_one,one_mul]
end
end SelfNormalized.AdmissibleMixture
#print axioms SelfNormalized.AdmissibleMixture.scalar_split
