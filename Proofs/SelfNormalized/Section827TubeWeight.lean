import SelfNormalized.Section827PopResult
import SelfNormalized.Section827MixMark
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p : ℕ} {b ρ M : ℝ} {P : RowLaw p}

def rowSix (y:Fin p→ℝ):ℝ:=1+∑j,y j^6

theorem rowSix_int (hm:momentBound P 6 M):
    let μ:Measure (Fin p→ℝ):=P
    Integrable rowSix μ ∧ (∫y,rowSix y ∂μ)≤1+p*|M|:=by
  intro μ
  have cq(t:ℝ):|t|^(6:ℝ)=t^(6:ℕ):=by
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,Real.rpow_natCast,(show Even 6 by decide).pow_abs]
  have i(j:Fin p):Integrable (fun y=>y j^6) μ ∧ (∫y,y j^6 ∂μ)≤M:=by
    simpa only [cq] using hm j
  have it:=integrable_finset_sum Finset.univ fun j _=>(i j).1
  refine ⟨(integrable_const _).add it,?_⟩
  unfold rowSix
  rw [integral_add (integrable_const _) it,integral_finset_sum _ (fun j _=>(i j).1)]
  have h: (∑j:Fin p,∫y,y j^6 ∂μ)≤∑_:Fin p,|M|:=
    Finset.sum_le_sum fun j _=>(i j).2.trans (le_abs_self _)
  simpa using add_le_add (le_refl (1:ℝ)) h

def rowWave (n:ℕ) (z:RankPlane p) (y:Fin p→ℝ):ℂ:=
  Complex.exp (((lin n z y+quad n z y):ℝ)*Complex.I)

theorem rowSix_wave (hm:momentBound P 6 M) (n:ℕ) (z:RankPlane p):
    let μ:Measure (Fin p→ℝ):=P
    Integrable (rowWave n z) μ ∧
    Integrable (fun y=>(rowSix y:ℂ)*rowWave n z y) μ ∧
    ‖∫y,(rowSix y:ℂ)*rowWave n z y ∂μ‖≤1+p*|M|:=by
  intro μ
  have fm:Measurable (rowWave n z):=by unfold rowWave lin quad rawFeature;fun_prop
  have eq(y:Fin p→ℝ):‖(rowSix y:ℂ)*rowWave n z y‖=rowSix y:=by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (show 0≤rowSix y by unfold rowSix;positivity),rowWave,
      Complex.norm_exp_ofReal_mul_I,mul_one]
  obtain ⟨it,b⟩:=rowSix_int hm
  refine ⟨(integrable_const (1:ℝ)).mono' fm.aestronglyMeasurable ?_,
    it.mono' (by apply Measurable.aestronglyMeasurable;unfold rowSix;fun_prop) ?_,?_⟩
  · filter_upwards with y
    rw [rowWave,Complex.norm_exp_ofReal_mul_I]
  · filter_upwards with y
    exact (eq y).le
  · refine (norm_integral_le_integral_norm _).trans ?_
    simp only [eq]
    exact b

theorem rowSix_split [NeZero n] (x:Rows n p) (z:RankPlane p):
    (sixthWidth x:ℂ)*Complex.exp ((planePair z (point x):ℂ)*Complex.I)=
      (1/(n:ℂ)^3)*∑i,(rowSix (x i):ℂ)*∏j,rowWave n z (x j):=by
  have eq:sixthWidth x=1/(n:ℝ)^3*∑i,rowSix (x i):=by
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    simp only [sixthWidth,rowSix,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    field_simp
    ring
  rw [eq,plane_pair,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum,←Finset.sum_mul]
  unfold rowWave
  push_cast
  ring

theorem actual_minus_one [NeZero n] (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (z:RankPlane p):
    ‖actual P n z ^ (n-1)‖≤exp (damping b ρ)*exp (-damping b ρ*min (n:ℝ) (firstEnergy z)):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (firstEnergy z/n)=min (n:ℝ) (firstEnergy z)/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  have ex:min (n:ℝ) (firstEnergy z)=(n:ℝ)*min 1 (firstEnergy z/n):=by
    rw [e,mul_div_cancel₀ _ np.ne']
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (actual_damping gap bp ru n z) _).trans ?_
  rw [←exp_nat_mul,←exp_add,ex,exp_le_exp,Nat.cast_sub (NeZero.one_le),Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (firstEnergy z/n))
    (damping_pos bp ru).le]

/-- Mark each sample row in turn by its share of the sixth-moment width.
The other rows retain their characteristic-function damping. -/
theorem sixth_cf [NeZero p] [NeZero n] (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (z:RankPlane p):
    ‖∫x,(sixthWidth x:ℂ)*Complex.exp ((planePair z (point x):ℂ)*Complex.I) ∂sample P n‖ ≤
      ((1+p*|M|)*exp (damping b ρ)/(n:ℝ)^2)*exp (-damping b ρ*min (n:ℝ) (firstEnergy z)):=by
  obtain ⟨hf,hi,bd⟩:=rowSix_wave hm n z
  let W:=∫y,(rowSix y:ℂ)*rowWave n z y ∂(P:Measure (Fin p→ℝ))
  let term:=fun (i:Fin n) (x:Rows n p)=>(rowSix (x i):ℂ)*∏j,rowWave n z (x j)
  have fac (i:Fin n):Integrable (term i) (sample P n) ∧
      (∫x,term i x ∂sample P n)=W*actual P n z^(n-1):=by
    simpa only [Finset.prod_singleton,Finset.card_singleton,pow_one] using
      mark_fact P (h:=fun y=>(rowSix y:ℂ)) hf hi ({i}:Finset (Fin n))
  simp_rw [rowSix_split]
  change ‖∫x,(1/(n:ℂ)^3)*∑i,term i x ∂sample P n‖≤_
  rw [integral_const_mul,integral_finset_sum _ (fun i _=>(fac i).1)]
  simp_rw [fun i=>(fac i).2]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast,norm_mul,Complex.norm_natCast,norm_mul]
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul bd (actual_minus_one (n:=n) gap bp ru z) (norm_nonneg _) (by positivity))
    np.le) (by positivity)).trans_eq ?_
  field_simp
  <;> ring

#print axioms sixth_cf
end SelfNormalized.TwoRunBounds.Pop
end
