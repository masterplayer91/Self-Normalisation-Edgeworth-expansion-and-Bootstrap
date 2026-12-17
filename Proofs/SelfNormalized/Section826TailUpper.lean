import SelfNormalized.Section826BoxSimultaneous
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
  {Y:X→ℝ} {D:ℝ}

/-- Signed upper deviation at any fixed positive distance. Shifting and
taking the positive part loses at most one unit after rescaling. -/
theorem sum_upper_third (ym:Measurable Y) (lp:MemLp Y 3 μ) (dp:0<D):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n →
    (Measure.pi (fun _:Fin n=>μ)).real
      {x|(n:ℝ)*((∫z,Y z ∂μ)+D)≤∑i,Y (x i)} ≤ C/(n:ℝ)^2:=by
  let c:=5/D
  have cp:0<c:=by unfold c;positivity
  let V:=fun z=>c*Y z
  have l:MemLp V 3 μ:=lp.const_mul _
  have vi:Integrable V μ:=l.integrable (by norm_num)
  have vs:Integrable (fun x=>V x^2) μ:=
    (l.mono_exponent (by norm_num: (2:ℝ≥0∞)≤3)).integrable_sq
  let B:=1+∫z,V z^2 ∂μ
  have bp:0<B:=by unfold B;exact add_pos_of_pos_of_nonneg one_pos (integral_nonneg fun _=>sq_nonneg _)
  let Z:=fun z=>max (V z+B) 0
  have zm:Measurable Z:=by unfold Z V;fun_prop
  have zn:∀z,0≤Z z:=fun _=>le_max_right _ _
  have zl:MemLp Z 3 μ:=(l.add (memLp_const B)).pos_part
  have z1:=zl.integrable (by norm_num)
  have z2:Integrable (fun z=>Z z^2) μ:=
    (zl.mono_exponent (by norm_num: (2:ℝ≥0∞)≤3)).integrable_sq
  have z3:Integrable (fun z=>Z z^3) μ:=by
    have e:MemLp Z (↑(3:ℕ):ℝ≥0∞) μ:=by norm_num;exact zl
    simpa only [Real.norm_eq_abs,abs_of_nonneg (zn _)] using e.integrable_norm_pow'
  have upper:(∫z,Z z ∂μ)≤c*(∫z,Y z ∂μ)+B+1:=by
    have viB:Integrable (fun z=>V z+B) μ:=vi.add (integrable_const B)
    have t:(∫z,Z z ∂μ)≤∫z,(V z+B)+V z^2/B ∂μ:=by
      apply integral_mono z1 ((vi.add (integrable_const B)).add (vs.div_const B))
      intro z
      refine max_le (le_add_of_nonneg_right (by positivity)) ?_
      apply (mul_le_mul_iff_of_pos_right bp).mp
      simp only [Pi.add_apply]
      rw [zero_mul,add_mul,div_mul_cancel₀ _ bp.ne']
      nlinarith only [sq_nonneg (B+V z),sq_nonneg B,sq_nonneg (V z)]
    rw [integral_add viB (vs.div_const B),integral_div,
      integral_add vi (integrable_const _),integral_const] at t
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at t
    have e:(∫z,V z ∂μ)=c*(∫z,Y z ∂μ):=integral_const_mul ..
    rw [e] at t
    exact t.trans (add_le_add le_rfl ((div_le_one bp).mpr (by unfold B;linarith)))
  let C:=(∫ z,Z z^3 ∂μ)+exp ((∫ z,Z z^2 ∂μ)+(∫ z,Z z^3 ∂μ))
  have cn:0≤∫z,Z z^3 ∂μ:=integral_nonneg fun z=>pow_nonneg (zn z) _
  refine ⟨C,add_pos_of_nonneg_of_pos cn (exp_pos _),?_⟩
  intro n hn
  refine (measureReal_mono ?_).trans (raw_scatter_upper μ n hn Z zm zn z1 z2 z3)
  intro x hx
  change (n:ℝ)*((∫z,Y z ∂μ)+D)≤∑i,Y (x i) at hx
  have e:c*D=5:=div_mul_cancel₀ _ dp.ne'
  have d:(∫z,Z z ∂μ)+4≤c*((∫z,Y z ∂μ)+D)+B:=by linarith
  refine (mul_le_mul_of_nonneg_left d (Nat.cast_nonneg n)).trans ?_
  refine le_trans ?_ (Finset.sum_le_sum (s:=Finset.univ) (f:=fun i=>c*Y (x i)+B)
    (g:=fun i=>Z (x i)) (fun _ _=>le_max_left _ _))
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_add,mul_left_comm (n:ℝ) c]
  exact add_le_add (mul_le_mul_of_nonneg_left hx cp.le) le_rfl

#print axioms sum_upper_third

end SelfNormalized.TwoRunBounds
end
