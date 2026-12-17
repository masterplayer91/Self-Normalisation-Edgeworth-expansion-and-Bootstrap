import DeletedGaussianTail
noncomputable section
namespace SelfNormalized.MarkedSampleDeletion
open DeletedGaussianTail MeasureTheory ProbabilityTheory Real Set PositiveScalar Finset
open scoped BigOperators

private theorem small_cross {m k:ℕ} (g:Fin m→ℝ) (z:Fin k→ℝ) {x:ℝ}
    (x1:1≤x) (small:1≤x^2-(k:ℝ)) (cross:x<Deletion.root (Sum.elim g z)) :
    sqrt (x^2-(k:ℝ))<Student.selfRoot g := by
  let I : Finset (Fin m ⊕ Fin k):=univ.map Function.Embedding.inr
  have c:Iᶜ=univ.map (Function.Embedding.inl:Fin m ↪ (Fin m ⊕ Fin k)):=by
    ext v;cases v <;> simp [I,Finset.mem_map]
  have energy:=Deletion.delete_rows (Sum.elim g z) I
  rw [c] at energy
  simp only [Finset.sum_map,Function.Embedding.inl_apply,Sum.elim_inl,
    I,Finset.card_map,Finset.card_univ,Fintype.card_fin] at energy
  change (max (Deletion.root (Sum.elim g z)) 0)^2≤(max (Student.selfRoot g) 0)^2+k at energy
  rw [max_eq_left (by linarith)] at energy
  have sq : x^2 < (Deletion.root (Sum.elim g z))^2:=by
    exact pow_lt_pow_left₀ cross (by linarith) (by decide)
  have p:0<Student.selfRoot g:=by
    by_contra! np
    rw [max_eq_right np] at energy
    linarith
  rw [max_eq_left p.le] at energy
  exact (sqrt_lt' p).mpr (by linarith)

def constant : ℝ := max 2 (Q 1)⁻¹

/-- Finite-sample conditional estimate with arbitrary values in all marked
rows. Only the marginal law of the remaining Gaussian rows is required. -/
theorem arbitrary_marks {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {m k:ℕ} (g:Ω→Fin m→ℝ) (z:Ω→Fin k→ℝ) (hg:MeasurePreserving g μ (iidNormal m))
    {x:ℝ} (x1:1≤x)
    (enough:1≤x^2-(k:ℝ) → 6≤(m:ℝ) ∧ 16*shapeConstant≤(m:ℝ) ∧
      200*shapeConstant*(1+x^4)≤(m:ℝ)) :
    μ.real {ω|x<Deletion.root (Sum.elim (g ω) (z ω))} ≤ constant*Q x*(exp 1)^k := by
  have qp:0≤Q x:=(CriticalProducts.gaussian_survival_pos x).le
  have ek:0≤exp (k:ℝ):=(exp_pos _).le
  have expo: (exp 1)^k=exp (k:ℝ):=by rw [←exp_nat_mul];simp
  rw [expo]
  by_cases sm:1≤x^2-(k:ℝ)
  · let t:=sqrt (x^2-k)
    have mon:=measureReal_mono (μ:=μ) (show {ω|x<Deletion.root (Sum.elim (g ω) (z ω))}⊆
      g ⁻¹' {v|t<Student.selfRoot v} from fun ω h=> small_cross _ _ x1 sm h)
    have me : Measurable (Student.selfRoot (n:=m)):=by
      unfold Student.selfRoot Student.total Student.sumsq;fun_prop
    have tail : μ.real (g ⁻¹' {v|t<Student.selfRoot v})=1-rawCdf m t:=by
      unfold Measure.real
      rw [hg.measure_preimage (measurableSet_lt measurable_const me).nullMeasurableSet]
      change (iidNormal m).real _=_
      rw [show {v|t<Student.selfRoot v}={v|Student.selfRoot v≤t}ᶜ by ext;simp,
         measureReal_compl (measurableSet_le me measurable_const),measureReal_univ_eq_one]
      rfl
    apply mon.trans
    rw [tail]
    obtain ⟨h6,h16,b⟩:=enough sm
    apply (retained x1 (Nat.cast_nonneg _) sm h6 h16 b).trans
    calc 2*exp (k:ℝ)*Q x = 2*Q x*exp (k:ℝ):=by ring
         _ ≤ _ := by gcongr;exact le_max_left _ _
  · apply measureReal_le_one.trans
    apply (many_deletions x1 (by linarith : x^2-1≤(k:ℝ))).trans
    calc _ = (Q 1)⁻¹*Q x*exp (k:ℝ):=by ring
         _ ≤ _ := by gcongr;exact le_max_right _ _
end SelfNormalized.MarkedSampleDeletion
#print axioms SelfNormalized.MarkedSampleDeletion.arbitrary_marks
