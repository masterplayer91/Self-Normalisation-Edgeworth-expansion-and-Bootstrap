import SelfNormalized.Section828LiftBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

theorem lift_mean_pow (P:RowLaw p) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ):
    (∫x,liftOsc z v x ∂sample P n)=liftMean P n z v^n:=by
  change phi (sample P n) (fun x=>∑i,liftTerm n z v (x i))=_
  unfold sample liftMean liftRow
  rw [independent_phases _ (fun _:Fin n=>liftTerm n z v)]
  simp [phi]

theorem lift_cf [NeZero n] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (hv:∀j:degreeSlots p 1,v j=0):
    ‖∫x,liftOsc z v x ∂sample P n‖ ≤ exp (-damping b ρ*min (n:ℝ) (firstEnergy (z,0))):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (firstEnergy (z,0)/n)=min (n:ℝ) (firstEnergy (z,0))/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  rw [lift_mean_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (lift_damping gap bp ru n z v hv) _).trans_eq ?_
  rw [←exp_nat_mul,e]
  congr 1;field_simp;ring

theorem lift_six_wave (hm:momentBound P 6 M) (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (liftRow n z v) μ ∧
    Integrable (fun y=>(rowSix y:ℂ)*liftRow n z v y) μ ∧
    ‖∫y,(rowSix y:ℂ)*liftRow n z v y ∂μ‖≤1+p*|M|:=by
  intro μ
  have fm:Measurable (liftRow n z v):=by unfold liftRow liftTerm lin rawFeature;fun_prop
  have eq(y:Fin p→ℝ):‖(rowSix y:ℂ)*liftRow n z v y‖=rowSix y:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤rowSix y by unfold rowSix;positivity),liftRow,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  obtain ⟨it,b⟩:=rowSix_int hm
  refine ⟨(integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable ?_,
    it.mono' (by apply Measurable.aestronglyMeasurable;unfold rowSix;fun_prop) ?_,?_⟩
  · filter_upwards with y
    rw [liftRow,Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with y
    exact (eq y).le
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp only [eq]
    exact b

theorem lift_six_split [NeZero n] (x:Rows n p) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ):
    (sixthWidth x:ℂ)*liftOsc z v x=
      (1/(n:ℂ)^3)*∑i,(rowSix (x i):ℂ)*∏j,liftRow n z v (x j):=by
  have eq:sixthWidth x=1/(n:ℝ)^3*∑i,rowSix (x i):=by
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    simp only [sixthWidth,rowSix,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp
    ring
  rw [eq,liftOsc,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,←Finset.sum_mul]
  unfold liftRow
  push_cast
  ring

theorem lift_minus_one [NeZero n] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (hv:∀j:degreeSlots p 1,v j=0):
    ‖liftMean P n z v ^ (n-1)‖≤exp (damping b ρ)*exp (-damping b ρ*min (n:ℝ) (firstEnergy (z,0))):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (firstEnergy (z,0)/n)=min (n:ℝ) (firstEnergy (z,0))/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  have ex:min (n:ℝ) (firstEnergy (z,0))=(n:ℝ)*min 1 (firstEnergy (z,0)/n):=by
    rw [e,mul_div_cancel₀ _ np.ne']
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (lift_damping gap bp ru n z v hv) _).trans ?_
  rw [←exp_nat_mul,←exp_add,ex,exp_le_exp,Nat.cast_sub (NeZero.one_le),Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (firstEnergy (z,0)/n))
    (damping_pos bp ru).le]

/-- Mark each sample row in turn by its share of the sixth-moment width.
The other rows retain their characteristic-function damping. -/
theorem lift_sixth_cf [NeZero p] [NeZero n] (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (hv:∀j:degreeSlots p 1,v j=0):
    ‖∫x,(sixthWidth x:ℂ)*liftOsc z v x ∂sample P n‖ ≤
      ((1+p*|M|)*exp (damping b ρ)/(n:ℝ)^2)*exp (-damping b ρ*min (n:ℝ) (firstEnergy (z,0))):=by
  obtain ⟨hf,hi,bd⟩:=lift_six_wave hm n z v
  let W:=∫y,(rowSix y:ℂ)*liftRow n z v y ∂(P:Measure (Fin p→ℝ))
  let term:=fun (i:Fin n) (x:Rows n p)=>(rowSix (x i):ℂ)*∏j,liftRow n z v (x j)
  have fac (i:Fin n):Integrable (term i) (sample P n) ∧
      (∫x,term i x ∂sample P n)=W*liftMean P n z v^(n-1):=by
    simpa only [Finset.prod_singleton,Finset.card_singleton,pow_one] using
      mark_fact P (h:=fun y=>(rowSix y:ℂ)) hf hi ({i}:Finset (Fin n))
  simp_rw [lift_six_split]
  change ‖∫x,(1/(n:ℂ)^3)*∑i,term i x ∂sample P n‖≤_
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>(fac i).1)]
  simp_rw [fun i=>(fac i).2]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast,norm_mul,Complex.norm_natCast,norm_mul]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul bd (lift_minus_one (n:=n) gap bp ru z v hv) (norm_nonneg _) (by positivity))
    np.le) (by positivity)).trans_eq ?_
  field_simp
  ring

#print axioms lift_cf
#print axioms lift_sixth_cf
end SelfNormalized.TwoRunBounds.Pop
end
