import SelfNormalized.Section823Strip
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one sample)
open WildTangentStrip (halves iid_halves_preserving recover_halves)
set_option maxHeartbeats 1600000
variable {n k l p : ℕ} {L C e M:ℝ} {P:RowLaw p}


/-- The width is paid on the same rows as the score. Only the proof
uses two parts of the sample. -/
theorem random_strip [NeZero k] [NeZero l] (hm:momentBound P 6 M) (cn:0≤C) (ln:0≤L)
    {g:Rows (k+l) p → ℝ} (gm:Measurable g)
    (first:fixedStrip P C e (fun x:Rows k p=>fun y:Rows l p=>g (Fin.append x y)))
    (second:fixedStrip P C e (fun y:Rows l p=>fun x:Rows k p=>g (Fin.append x y))) :
    (sample P (k+l)).real {x| |g x|≤L*sixthWidth x} ≤
      C*(2*L*((1+p*M)/(k:ℝ)^2))+e + (C*(2*L*((1+p*M)/(l:ℝ)^2))+e):=by
  let E:Set (Rows k p×Rows l p):={z| |g (Fin.append z.1 z.2)|≤2*L*sixthWidth z.1}
  let F:Set (Rows l p×Rows k p):={z| |g (Fin.append z.2 z.1)|≤2*L*sixthWidth z.1}
  have u:Measurable (fun z:Rows k p×Rows l p=>g (Fin.append z.1 z.2)):=gm.comp append_meas
  have v:Measurable (fun z:Rows l p×Rows k p=>g (Fin.append z.2 z.1)):=u.comp measurable_swap
  have em:MeasurableSet E:=measurableSet_le u.abs
    (measurable_const.mul (sixthWidth_measurable.comp measurable_fst))
  have fm:MeasurableSet F:=measurableSet_le v.abs
    (measurable_const.mul (sixthWidth_measurable.comp measurable_fst))
  let T:= E ∪ (Prod.swap ⁻¹' F)
  have tm:MeasurableSet T:=em.union (measurable_swap fm)
  have sub:{x| |g x|≤L*sixthWidth x} ⊆ (halves k l) ⁻¹' T:=by
    intro x hx
    let u:=(halves k l x).1
    let v:=(halves k l x).2
    have eq:Fin.append u v=x:=recover_halves x
    have z:=split_sixth u v
    rw [eq] at z
    have b:|g x|≤L*(sixthWidth u+sixthWidth v):=le_trans hx (mul_le_mul_of_nonneg_left z ln)
    change |g (Fin.append u v)|≤2*L*sixthWidth u ∨ |g (Fin.append u v)|≤2*L*sixthWidth v
    rw [eq]
    exact or_iff_not_imp_left.mpr fun h=>by linarith only [b,h]
  have t:=measureReal_mono (μ:=sample P (k+l)) sub
  rw [(iid_halves_preserving P k l).measureReal_preimage tm.nullMeasurableSet] at t
  have q:=t.trans (measureReal_union_le _ _)
  rw [Measure.measurePreserving_swap.measureReal_preimage fm.nullMeasurableSet] at q
  exact q.trans (add_le_add (fixed_to_random hm cn ln u first) (fixed_to_random hm cn ln v second))

theorem balanced_scale [NeZero n] [NeZero k] (bal:n≤3*k) (mn:0≤M):
    (1+(p:ℝ)*M)/(k:ℝ)^2 ≤ 9*(1+p*M)/(n:ℝ)^2:=by
  have kp:0<(k:ℝ):=by exact_mod_cast NeZero.pos k
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have b:(n:ℝ)≤3*k:=by exact_mod_cast bal
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ np.le b 2)
    (show 0≤1+(p:ℝ)*M by positivity)).trans_eq (by ring)

theorem balanced_strip [NeZero k] [NeZero l] [NeZero (k+l)] (kl:k+l≤3*k) (lk:k+l≤3*l)
    (hm:momentBound P 6 M) (mn:0≤M) (cn:0≤C) (ln:0≤L)
    {g:Rows (k+l) p → ℝ} (gm:Measurable g)
    (first:fixedStrip P C e (fun x:Rows k p=>fun y:Rows l p=>g (Fin.append x y)))
    (second:fixedStrip P C e (fun y:Rows l p=>fun x:Rows k p=>g (Fin.append x y))) :
    (sample P (k+l)).real {x| |g x|≤L*sixthWidth x} ≤
      36*C*L*(1+p*M)/((k+l:ℕ):ℝ)^2+2*e:=by
  have g₁:=mul_le_mul_of_nonneg_left (balanced_scale (p:=p) kl mn) (show 0≤C*(2*L) by positivity)
  have g₂:=mul_le_mul_of_nonneg_left (balanced_scale (p:=p) lk mn) (show 0≤C*(2*L) by positivity)
  refine (random_strip hm cn ln gm first second).trans ?_
  rw [←mul_assoc C (2*L),←mul_assoc C (2*L)]
  exact (add_le_add (add_le_add g₁ le_rfl) (add_le_add g₂ le_rfl)).trans_eq (by ring)

end SelfNormalized.TwoRunBounds
