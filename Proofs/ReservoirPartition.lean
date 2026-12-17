import EmpiricalDensityLaw
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
def finiteGroup {p:ℕ}(I:Type*)[Fintype I](μ:Measure (EV p))(h:ℝ):Measure (EV p):=
  (Measure.pi (fun _:I=>μ)).map (fun z:I→EV p=>h • ∑i,z i)
instance {p:ℕ}(I:Type*) [Fintype I](μ:Measure (EV p))[IsProbabilityMeasure μ](h:ℝ):IsProbabilityMeasure (finiteGroup I μ h):=by
  letI:IsProbabilityMeasure (Measure.pi (fun _:I=>μ)):=Measure.pi.instIsProbabilityMeasure _
  exact isProbabilityMeasure_map (by fun_prop:Measurable (fun z:I→EV p=>h • ∑i,z i)).aemeasurable

theorem finiteGroup_char {p:ℕ}(I:Type*)[Fintype I](μ:Measure (EV p))[IsProbabilityMeasure μ](h:ℝ)(t:EV p):
    charFun (finiteGroup I μ h) t=(charFun μ (h • t))^(Fintype.card I):=by
  unfold finiteGroup
  rw [charFun_apply,integral_map (by fun_prop:Measurable (fun z:I→EV p=>h • ∑i,z i)).aemeasurable ((by fun_prop:Continuous (fun x:EV p=>Complex.exp ((⟪x,t⟫:ℂ)*Complex.I)))).aestronglyMeasurable]
  simp_rw [real_inner_smul_left,←real_inner_smul_right,sum_inner]
  change Cramer.phi (Measure.pi (fun _:I=>μ)) (fun x=>∑i,⟪x i,h • t⟫)=_
  rw [Cramer.independent_phases (fun _:I=>μ) (fun _ y=>⟪y,h • t⟫)]
  change (∏_i:I,charFun μ (h • t))=_
  simp
theorem join_groups {p G:ℕ}(I:Type*)[Fintype I](μ:Measure (EV p))[IsProbabilityMeasure μ](h:ℝ)
    (m:Fin G→ℕ)(tot:∑i,m i=Fintype.card I):
    finiteGroup I μ h=sumGroups (fun i=>groupLaw μ (m i) h):=by
  letI (i:Fin G):IsProbabilityMeasure (groupLaw μ (m i) h):=groupProbability _ _ _
  apply Measure.ext_of_charFun;funext t;rw [finiteGroup_char,sumGroups_char]
  have f(i:Fin G):charFun (groupLaw μ (m i) h) t=(charFun μ (h • t))^(m i):=by
    simpa only [Fintype.card_fin] using finiteGroup_char (Fin (m i)) μ h t
  simp_rw [f];rw [prod_pow_eq_pow_sum,tot]

theorem balanced_groups {N G:ℕ}(gp:0<G)(large:G≤N):
    ∃m:Fin G→ℕ,(∑i,m i)=N ∧ (∀i,m i≤N) ∧ ∀i,(N:ℝ)/(2*G)≤(m i:ℝ):=by
  let j:Fin G:=⟨0,gp⟩
  let m:=fun i:Fin G=>N/G+(if i=j then N%G else 0)
  have eqn:∑i,m i=N:=by simpa [m,sum_add_distrib] using Nat.div_add_mod N G
  have nz:1≤N/G:=Nat.one_le_div_iff gp |>.mpr large
  have num: N ≤ 2*G*(N/G):=by
    have cr:=Nat.mod_lt N gp
    have mod:=Nat.div_add_mod N G
    have lower:G≤G*(N/G):=by simpa only [Nat.mul_one] using Nat.mul_le_mul_left G nz
    rw [Nat.mul_assoc];omega
  refine ⟨m,eqn,fun i=>eqn▸single_le_sum (s:=univ) (f:=m) (fun a _=>Nat.zero_le _) (mem_univ i),?_⟩
  intro i;apply (div_le_iff₀ (by positivity : 0<(2:ℝ)*G)).mpr
  have mn: N/G≤m i:=Nat.le_add_right _ _
  exact_mod_cast calc N≤2*G*(N/G):=num
                      _≤2*G*m i:=Nat.mul_le_mul_left _ mn
                      _=m i*(2*G):=Nat.mul_comm _ _
end SelfNormalized.EmpiricalOrdinary.AnyBand
