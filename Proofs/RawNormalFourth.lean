import RawCoordinateDirections
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification
private abbrev N:=gaussianReal 0 1
private def gm(k:ℕ):ℝ:=∫x:ℝ,x^k ∂N
private theorem gm0:gm 0=1:=by simp [gm]
private theorem gm1:gm 1=0:=by
  have m:=(RareMoments.moments (A:=0) (q:=0) (by norm_num) (by norm_num)).1
  letI:=RareColumns.markLaw_probability (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1)
  have e:∀z:RareColumns.Cell×ℝ,RareMoments.entry 0 z=z.2:=by intro z;simp [RareMoments.entry,PolynomialJoint.shift]
  simp_rw [e] at m;unfold RareMoments.law at m
  have h:=integral_fun_snd (fun x:ℝ=>x) (μ:=RareColumns.markLaw 0) (ν:=RareMoments.normal)
  rw [h] at m
  simpa [gm] using m
private theorem gm2:gm 2=1:=PositiveScalar.normal_moment_24.1
private theorem gm4:gm 4=3:=PositiveScalar.normal_moment_24.2

private theorem countIntegral {p}(K:List (Fin p)):
    (∫x:Vec p,MomentJets.raw K x ∂(Measure.pi (fun _:Fin p=>N)))=∏i∈K.toFinset,gm (K.count i):=by
  simp_rw [SharpArbitraryMarks.raw_powers]
  letI:MeasureSpace ℝ:=⟨N⟩
  haveI:IsProbabilityMeasure (volume:Measure ℝ):=inferInstanceAs (IsProbabilityMeasure N)
  have g:=integral_fintype_prod_eq_prod (Fin p) (E:=fun _=>ℝ) (fun i x=>x^(K.count i))
  refine g.trans ?_
  symm;apply Finset.prod_subset (Finset.subset_univ _);intro i _ no
  change gm (K.count i)=1
  rw [List.count_eq_zero.mpr (by simpa using no),gm0]

/-- The Isserlis four-moment identity for the genuine reference normals,
including repeated and coincident coordinate labels. -/
theorem iid_normal_four {p}(a b c d:Fin p):
    (∫x:Vec p,x a*x b*x c*x d ∂(Measure.pi (fun _:Fin p=>N))) =
      (if a=b ∧ c=d then 1 else 0)+(if a=c ∧ b=d then 1 else 0)+(if a=d ∧ b=c then 1 else 0):=by
  have h:=countIntegral [a,b,c,d]
  simp only [MomentJets.raw,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  rw [show (fun x:Vec p=>x a*x b*x c*x d)=fun x=>x a*(x b*(x c*x d)) by funext x;ring,h]
  by_cases hba:b=a
  · subst b
    by_cases hca:c=a
    · subst c
      by_cases hda:d=a
      · subst d
        norm_num [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
      · have had : a≠d:=Ne.symm hda
        simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
    · have hac : a≠c:=Ne.symm hca
      by_cases hda:d=a
      · subst d
        simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
      · have had : a≠d:=Ne.symm hda
        by_cases hdc:d=c
        · subst d
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
        · have hcd : c≠d:=Ne.symm hdc
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
  · have hab : a≠b:=Ne.symm hba
    by_cases hca:c=a
    · subst c
      by_cases hda:d=a
      · subst d
        simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
      · have had : a≠d:=Ne.symm hda
        by_cases hdb:d=b
        · subst d
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
        · have hbd : b≠d:=Ne.symm hdb
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
    · have hac : a≠c:=Ne.symm hca
      by_cases hcb:c=b
      · subst c
        by_cases hda:d=a
        · subst d
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
        · have had : a≠d:=Ne.symm hda
          by_cases hdb:d=b
          · subst d
            simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
          · have hbd : b≠d:=Ne.symm hdb
            simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
      · have hbc : b≠c:=Ne.symm hcb
        by_cases hda:d=a
        · subst d
          simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
        · have had : a≠d:=Ne.symm hda
          by_cases hdb:d=b
          · subst d
            simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
          · have hbd : b≠d:=Ne.symm hdb
            by_cases hdc:d=c
            · subst d
              simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]
            · have hcd : c≠d:=Ne.symm hdc
              simp_all [List.count_cons,beq_iff_eq,gm0,gm1,gm2,gm4]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.iid_normal_four
