import SelfNormalized.Section839IntPopSum
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

open EvenFit.One.Trilinear (Cubic monomial coeff unit)
variable {Y:Vec p→ℝ} {L:ℝ}
namespace Response

theorem cubic_contract_mean (law:dataClass P M κ K) {f:Vec p→ℝ} (hf:Cubic f) :
    (∫ v,f v ∂(P:Measure (Vec p))) = contract (mom3 P) f := by
  let t:=fun i j k (v:Vec p)=>coeff f i j k*(v i*v j*v k)
  have eq(v):f v=∑i,∑j,∑k,t i j k v:=hf v
  have x(i j k):Integrable (t i j k) (P:Measure (Vec p)):=
    (cubic_integrable law (monomial i j k)).const_mul _
  have y(i j):Integrable (fun v=>∑k,t i j k v) (P:Measure (Vec p)):=
    integrable_finset_sum _ (fun k _=>x i j k)
  have z(i):Integrable (fun v=>∑j,∑k,t i j k v) (P:Measure (Vec p)):=
    integrable_finset_sum _ (fun j _=>y i j)
  rw [contract_apply]
  conv_lhs => rw [funext eq,integral_finset_sum _ (fun i _=>z i)]
  apply sum_congr rfl;intro i _
  rw [integral_finset_sum _ (fun j _=>y i j)]
  apply sum_congr rfl;intro j _
  rw [integral_finset_sum _ (fun k _=>x i j k)]
  apply sum_congr rfl;intro k _
  unfold t
  rw [integral_const_mul]
  rfl

def crossScore (P:ProbabilityMeasure (Vec p)) (Y:Vec p→ℝ) (i:Fin p):=
  ∫ v,v i*Y v ∂(P:Measure (Vec p))

theorem score_cross (law:dataClass P M κ K) (h:HasScore (P:Measure (Vec p)) Y L) (i:Fin p):
    Integrable (fun v=>v i*Y v) (P:Measure (Vec p)) ∧ |crossScore P Y i|≤1+L:=by
  have sqi:Integrable (fun v:Vec p=>v i^2) (P:Measure (Vec p)):=by
    by_contra bad
    have e:=(law.1 i).2.1
    rw [integral_undef bad] at e
    norm_num at e
  have pt(v:Vec p):|v i*Y v|≤v i ^2 + Y v ^2:=by
    rw [abs_mul]
    nlinarith only [sq_abs (v i),sq_abs (Y v),sq_nonneg (|v i|-|Y v|),sq_nonneg (v i),sq_nonneg (Y v)]
  have ci:Integrable (fun v=>v i*Y v) (P:Measure (Vec p)):=
    (sqi.add h.second).mono' ((measurable_pi_apply i).mul h.meas).aestronglyMeasurable
      (Filter.Eventually.of_forall pt)
  refine ⟨ci,abs_integral_le_integral_abs.trans ((integral_mono ci.abs (sqi.add h.second) pt).trans ?_)⟩
  erw [integral_add sqi h.second,(law.1 i).2.1]
  exact add_le_add le_rfl h.est

theorem rowTerm_cubic (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s:ℝ) (J:Finset (Fin p)):Cubic (rowTerm P F s J):=by
    unfold rowTerm
    by_cases e : J = ∅
    · simp only [if_pos e]
      intro u
      simp [EvenFit.One.Trilinear.coeff]
    simp only [if_neg e]
    apply Cubic.sum; intro a
    apply Cubic.sum; intro b
    apply Cubic.sum; intro c
    apply Cubic.smul
    exact monomial _ _ _

theorem movedTerm_formula (law:dataClass P M κ K)
    (h:HasScore (P:Measure (Vec p)) Y L) (J:Finset (Fin p)) :
    (∫ v,movedTerm P F s g Y J v ∂(P:Measure (Vec p))) =
      contract (mom3 P) (rowTerm P F s J) + g*linLayer P F s J (crossScore P Y) := by
  let b:=fun i=> g * linLayer P F s J (unit i)
  let t:=fun i (v:Vec p)=>b i*(v i*Y v)
  have ti(i):Integrable (t i) (P:Measure (Vec p)):=(score_cross law h i).1.const_mul _
  have eq(v:Vec p):movedTerm P F s g Y J v=rowTerm P F s J v+∑i,t i v:=by
    unfold movedTerm t b
    rw [leg_expand J v]
    simp only [mul_sum,sum_mul,mul_assoc]
  rw [funext eq,integral_add (cubic_integrable law (rowTerm_cubic P F s J))
    (integrable_finset_sum _ fun i _=>ti i),cubic_contract_mean law (rowTerm_cubic P F s J),
    integral_finset_sum _ fun i _=>ti i,leg_expand J (crossScore P Y),mul_sum]
  congr 1
  apply sum_congr rfl; intro i _
  unfold t b crossScore
  rw [integral_const_mul,mul_assoc]

#print axioms movedTerm_formula
end Response
end OrdinaryWildThreeHalves.Calibration.Endpoints
