import SelfNormalized.Section828MainData
import SelfNormalized.Section828Slope
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {D N J K F C A :ℝ} {Mol:NumSpace p→ℝ}

def avgCost (p:ℕ) (M A F B L:ℝ):ℝ := A+(A+F)*|1+p*M|+B*L

theorem mean_abs_mark (hm:momentBound P 6 M)
    {h:ℝ→Rows n p→ℝ} {S:Set (Rows n p)}
    (cl:CloseModel P n η A F L h S) (an:0≤A) (fnn:0≤F) (ln:0≤L)
    (bn:0≤B) (ha:a∈Icc η (1-η)) (mm:Measurable (h a)) (bd:∀x,|h a x|≤B):
    Integrable (h a) (sample P n) ∧
    (∫x,|h a x| ∂sample P n)≤avgCost p M A F B L/n:=by
  have ne:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have np:=zero_lt_one.trans_le ne
  have i:Integrable (h a) (sample P n):=(integrable_const B).mono' mm.aestronglyMeasurable
    (ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact bd x)
  refine ⟨i,?_⟩
  obtain ⟨wi,we⟩:=sixthWidth_mean (n:=n) P M hm
  have w:=we.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have j:Integrable (fun x=>|h a x|-A/n) (sample P n):=i.abs.sub (integrable_const _)
  have localBd(x)(hx:x∉S):|h a x|-A/n≤((A+F)*n)*sixthWidth x:=by
    have wn:0≤sixthWidth x:=(sixthWidth_pos x).le
    have sq:√(sixthWidth x)≤(n:ℝ)*sixthWidth x+1/n:=by
      rw [←sub_le_iff_le_add',le_div_iff₀ np]
      have y:=sq_nonneg ((n:ℝ)*√(sixthWidth x)-1)
      rw [sub_sq,mul_pow,sq_sqrt wn] at y
      nlinarith only [y,mul_nonneg (sq_nonneg (n:ℝ)) wn]
    have b:=cl.near x hx a ha
    rw [abs_sub_comm] at b
    have z:=(abs_sub_le (h a x) (displacement a x) 0)
    rw [sub_zero,sub_zero] at z
    have s:=(cl.size x hx a ha).trans (mul_le_mul_of_nonneg_left sq an)
    have e:=le_mul_of_one_le_right (mul_nonneg fnn wn) ne
    rw [mul_add,←mul_div_assoc,mul_one] at s
    linarith only [b,z,s,e]
  have v:=exceptional_integral j wi (fun x=>(sixthWidth_pos x).le)
    (by positivity:0≤(A+F)*n) bn
    (fun x=>(sub_le_self _ (div_nonneg an np.le)).trans (bd x)) localBd cl.prob w
  rw [integral_sub i.abs (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at v
  refine (sub_le_iff_le_add.mp v).trans ?_
  have e:(B*(L/(n:ℝ)^2))≤B*(L/n):=mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left ln np (by nlinarith)) bn
  refine (add_le_add (add_le_add le_rfl e) le_rfl).trans_eq ?_
  unfold avgCost
  field_simp
  <;>ring

#print axioms mean_abs_mark

end SelfNormalized.TwoRunBounds.Pop
end
