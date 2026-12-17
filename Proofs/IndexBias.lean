import Self_Normalized_Bootstrap
open MeasureTheory Function Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalMomentBias
variable {E:Type*}[MeasurableSpace E]

theorem selected_iid {n k:ℕ}(μ:Measure E)[IsProbabilityMeasure μ](i:Fin k→Fin n)
    (inj:Injective i):
    MeasurePreserving (fun x:Fin n→E=> fun j=>x (i j)) (Measure.pi (fun _=>μ)) (Measure.pi (fun _=>μ)):=by
  classical
  have meas:Measurable (fun x:Fin n→E=>fun j=>x (i j)):=measurable_pi_lambda _ fun j=>measurable_pi_apply _
  refine ⟨meas,(Measure.pi_eq (fun S mS=>?_)).symm⟩
  let g (j:Fin n) : Set E :=if h:j∈Set.range i then S ((Equiv.ofInjective i inj).symm ⟨j,h⟩) else univ
  have inside (j:Fin k):g (i j)=S j:=by simp [g,Equiv.ofInjective_symm_apply]
  have outside (j:Fin n)(h:j∉Set.range i):g j=univ:=dif_neg h
  have sets:(fun (x:Fin n→E) j=>x (i j)) ⁻¹' univ.pi S=univ.pi g:=by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi]
    constructor
    · intro h j;by_cases e:j∈range i
      · obtain ⟨t,rfl⟩:=e;rw [inside];exact h t
      · rw [outside _ e];exact mem_univ _
    · intro h j;simpa [inside] using h (i j)
  rw [Measure.map_apply meas (MeasurableSet.univ_pi mS),sets,Measure.pi_pi]
  symm
  apply Fintype.prod_of_injective i inj
  · intro j hj; rw [outside _ hj,measure_univ]
  · intro j;rw [inside]

def biased (k n:ℕ)(F:(Fin k→Fin n)→ℝ):ℝ:=
  (∑ i,F i)/(n:ℝ)^k

/-- If sampling labels are distinct the integrals agree exactly. This bound
charges only the repeated-label tables, without requiring square integrability
of the fitted product of moments. -/
theorem collision_bias {n k:ℕ} (hn:0<n)(μ:Measure E)[IsProbabilityMeasure μ]
    (K:(Fin k→E)→ℝ) (Km:Measurable K) (B:ℝ)
    (expense:∀i:Fin k→Fin n,
      |(∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-
       (∫y:Fin k→E,K y ∂Measure.pi (fun _=>μ))|≤B):
    let A:=∫y:Fin k→E,K y ∂Measure.pi (fun _=>μ)
    let bad:Finset (Fin k→Fin n):=Finset.univ.filter (fun i=>¬Injective i)
    |biased k n (fun i=>∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ))-A|≤
      (bad.card:ℝ)*B/(n:ℝ)^k:=by
  classical
  intro A bad
  let f:=fun (i:Fin k→Fin n)=>∫x:Fin n→E,K (fun j=>x (i j)) ∂Measure.pi (fun _=>μ)
  have agree (i:Fin k→Fin n)(inj:Injective i):f i=A:=by
    let sv:=selected_iid μ i inj
    dsimp only [f,A]
    rw [←sv.map_eq,integral_map sv.measurable.aemeasurable Km.aestronglyMeasurable]
  have dn:0<(n:ℝ)^k:=pow_pos (by exact_mod_cast hn) _
  have sz:(Fintype.card (Fin k→Fin n):ℝ)=(n:ℝ)^k:=by simp
  have cst:(∑ _i:Fin k→Fin n,A)=(n:ℝ)^k*A:=by simp [nsmul_eq_mul]
  change |(∑i,f i)/(n:ℝ)^k-A|≤_
  rw [show (∑i,f i)/(n:ℝ)^k-A=(∑i,(f i-A))/(n:ℝ)^k by rw [Finset.sum_sub_distrib,cst];field_simp,abs_div,abs_of_pos dn]
  apply div_le_div_of_nonneg_right _ dn.le
  calc |∑ i,(f i-A)|≤∑i,|f i-A|:=Finset.abs_sum_le_sum_abs ..
       _ = ∑i ∈ bad,|f i-A|:=by
        symm
        exact Finset.sum_subset (Finset.filter_subset ..) (by
          intro i _ hb
          have good:Injective i:=by simpa [bad] using hb
          simp [agree i good])
       _ ≤ ∑_i ∈ bad,B:=Finset.sum_le_sum (fun i _=>expense i)
       _ = _:=by simp [nsmul_eq_mul]

end SelfNormalized.EmpiricalMomentBias
