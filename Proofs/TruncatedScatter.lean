import FiniteMomentTable
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalEndpoint PolynomialBandShift
variable {p:ℕ}
abbrev Term (p:ℕ):=Option (Fin p)×Option (Fin p)
def factor (i:Option (Fin p))(x:V p):ℝ:=i.elim 1 (fun j=>x j)
def rawTerm (t:Term p)(x:V p):ℝ:=factor t.1 x*factor t.2 x
def trimTerm (K:ℝ)(t:Term p)(x:V p):ℝ:=if ‖x‖≤K then rawTerm t x else 0
theorem factor_bound {x:V p}{D:ℝ}(d1:1≤D)(xd:‖x‖≤D)(i:Option (Fin p)):|factor i x|≤D:=by
  cases i with
  | none=>simpa [factor] using d1
  | some j=>exact (show |x j|≤‖x‖ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j).trans xd
theorem term_meas (t:Term p):Measurable (rawTerm t):=by
  have b(i:Option (Fin p)):Measurable (factor i : V p→ℝ):=by cases i <;>first|exact measurable_const|exact measurable_pi_apply _
  exact (b t.1).mul (b t.2)
theorem trim_meas (K:ℝ)(t:Term p): Measurable (trimTerm K t):=
  Measurable.ite (measurableSet_le measurable_id.norm measurable_const) (term_meas t) measurable_const
theorem trim_bound {K:ℝ}(K1:1≤K)(t:Term p)(x:V p):|trimTerm K t x|≤K^2:=by
  unfold trimTerm;split
  · rename_i h;rw [rawTerm,abs_mul,pow_two];exact mul_le_mul (factor_bound K1 h _) (factor_bound K1 h _) (abs_nonneg _) (by linarith)
  · simp [sq_nonneg]
theorem trim_difference {K:ℝ}(K1:1≤K)(t:Term p)(x:V p):|trimTerm K t x-rawTerm t x|≤‖x‖^3/K:=by
  have kp:0<K:=by linarith
  unfold trimTerm;split
  · simp;positivity
  · rename_i h
    rw [zero_sub,abs_neg,rawTerm,abs_mul,le_div_iff₀ kp]
    have xk:K≤‖x‖:=le_of_not_ge h
    have a:=mul_le_mul (factor_bound (K1.trans xk) le_rfl t.1) (factor_bound (K1.trans xk) le_rfl t.2) (abs_nonneg _) (norm_nonneg _)
    exact (mul_le_mul a xk kp.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)

theorem pop_trim [NeZero p](P:RowLaw p){M K:ℝ}(mom:momentBound P 3 M)(K1:1≤K)(t:Term p):
    |(∫x,trimTerm K t x ∂(P:Measure (V p)))-(∫x,rawTerm t x ∂(P:Measure (V p)))|≤p*M/K:=by
  let μ:Measure (V p):=P
  haveI:IsProbabilityMeasure μ:=P.2
  have q:=norm_moment P (by norm_num : (0:ℝ)≤3) mom
  have ui:Integrable (fun x:V p=>‖x‖^3) μ:=by simpa only [←Real.rpow_natCast  ‖_‖ 3] using q.1
  have ub:(∫x:V p,‖x‖^3 ∂μ)≤p*M:=by simpa only [←Real.rpow_natCast ‖_‖ 3] using q.2
  have ih:=ui.div_const K
  have ft:Integrable (trimTerm K t) μ:=(integrable_const (μ:=μ) (K^2)).mono' (trim_meas K t).aestronglyMeasurable (ae_of_all _ (fun x=>trim_bound K1 t x))
  have dif:Integrable (fun x=>trimTerm K t x-rawTerm t x) μ:=ih.mono' ((trim_meas K t).sub (term_meas t)).aestronglyMeasurable (ae_of_all _ (fun x=>trim_difference K1 t x))
  have fr:Integrable (rawTerm t) μ:=(ft.sub dif).congr (ae_of_all _ (fun x=>show trimTerm K t x -(trimTerm K t x-rawTerm t x)=rawTerm t x by ring))
  change |(∫x,trimTerm K t x ∂μ)-(∫x,rawTerm t x ∂μ)|≤_
  rw [←integral_sub ft fr]
  rw [←Real.norm_eq_abs]
  have fit:∀ᵐ x ∂μ,‖trimTerm K t x-rawTerm t x‖≤‖x‖^3/K:=ae_of_all _ (fun x=>trim_difference K1 t x)
  apply (norm_integral_le_of_norm_le ih fit).trans
  rw [integral_div];exact div_le_div_of_nonneg_right ub (by linarith)

theorem scatter_two [NeZero p](P:RowLaw p){M K δ:ℝ}(mom:momentBound P 3 M)(K1:1≤K)(ep:0<δ)(es:δ≤K^2)
    (n:ℕ)[NeZero n]:
    ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (V p)))).real E≤meansCost n (Fintype.card (Term p)) δ (K^2) ∧
      ∀x:Rows n p,x∉E →
      (∀t:Term p,|ravg (trimTerm K t) x-∫y,rawTerm t y ∂(P:Measure (V p))|≤2*δ+p*M/K) ∧
      ∃E':Set (Fin n→Fin n),(Measure.pi (fun _:Fin n=>EmpiricalTwoBands.indexLaw n)).real E'≤meansCost n (Fintype.card (Term p)) δ (K^2) ∧
      ∀σ:Fin n→Fin n,σ∉E'→∀t:Term p,|ravg (trimTerm K t) (fun i=>x (σ i))-∫y,rawTerm t y ∂(P:Measure (V p))|≤2*δ+p*M/K:=by
  haveI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have Kp:0<K:=by linarith
  obtain ⟨E,me,orig⟩:=two_means (P:Measure (V p)) (trimTerm K) (trim_meas K) (sq_pos_of_pos Kp) (trim_bound K1) ep es n
  refine ⟨E,me,?_⟩
  intro x hx
  obtain ⟨a,E',size,b⟩:=orig x hx
  refine ⟨fun t=>(abs_sub_le _ (∫y,trimTerm K t y ∂(P:Measure _)) _).trans (by linarith [a t,pop_trim P mom K1 t]),E',size,?_⟩
  intro σ hs t;exact (abs_sub_le _ (∫y,trimTerm K t y ∂(P:Measure _)) _).trans (add_le_add (b σ hs t) (pop_trim P mom K1 t))

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.scatter_two
