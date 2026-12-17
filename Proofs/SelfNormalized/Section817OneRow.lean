import SelfNormalized.Section817OnePower
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {α:Type*} [MeasurableSpace α]

def envelope (P:ProbabilityMeasure α) (f u:α→ℂ) :=
  max ‖mean P f‖ ‖mean P (modulate u f)‖

theorem one_row (n:ℕ) (P:ProbabilityMeasure α) (f z u:α→ℂ)
    (fm:Measurable f) (fb:∀x,‖f x‖≤1) (zm:Measurable z)
    (um:Measurable u) (iu:∀y,(u y).re=0) (ui:Integrable u (P:Measure α)) (uz:mean P u=0)
    {w:α→ℝ} {T A B:ℝ} (c:Charge (P:Measure α) w T) (tn:0≤T)
    (an:0≤A) (bn:0≤B)
    (ca:∀x,3*‖u x‖^2+‖u x‖*‖f x-1-z x‖ ≤ A*w x)
    (cb:∀x,‖u x*z x‖ ≤ B*w x) :
    Integrable (fun y=>u y*z y) (P:Measure α) ∧
    ‖(∫x,Complex.exp (∑i,u (x i))*tensor f x ∂sample P n)-
      (∫x,tensor f x ∂sample P n)-
        n*mean P (fun y=>u y*z y)*mean P f^(n-1)‖ ≤
      3*(n*(A*T+B*T*(n*(B*T))))*envelope P f u^(n-2) := by
  let μ:Measure α:=P
  let g:=modulate u f
  let l:=fun y=>u y*z y
  have li:Integrable l μ:=(c.int.const_mul B).mono' (um.mul zm).aestronglyMeasurable (ae_of_all _ cb)
  have fi:Integrable f μ:=(integrable_const _).mono' fm.aestronglyMeasurable (ae_of_all _ fb)
  have gb(y):‖g y‖≤1:=(mod_norm u f iu y).le.trans (fb y)
  have gi:Integrable g μ:=(integrable_const _).mono' (mod_meas um fm).aestronglyMeasurable (ae_of_all _ gb)
  have e(y):‖g y-f y-u y-l y‖≤A*w y:=by
    rw [show g y-f y-u y-l y=(Complex.exp (u y)-1-u y)*f y+u y*(f y-1-z y) by
      unfold g modulate l;ring]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) (fb y)).trans
      (small_exp (u y) (iu y)).2) le_rfl).trans (ca y)
  have a:‖mean P g-mean P f-mean P l‖≤A*T:=by
    have est:=norm_price c (fun y=>g y-f y-u y-l y) an e
    unfold mean at uz ⊢
    erw [integral_sub ((gi.sub fi).sub ui) li,integral_sub (gi.sub fi) ui,
      integral_sub gi fi,uz,sub_zero] at est
    exact est
  have b:‖mean P l‖≤B*T:=norm_price c l bn cb
  have eq(x:Fin n→α):Complex.exp (∑i,u (x i))*tensor f x=tensor g x:=by
    simp [tensor,g,modulate,prod_mul_distrib,Complex.exp_sum]
  refine ⟨li,?_⟩
  simp_rw [eq]
  rw [tensor_mean,tensor_mean]
  exact signed_power (le_max_of_le_left (norm_nonneg _))
    (max_le (unit_int _ _ fb) (unit_int _ _ gb)) (mul_nonneg an tn)
    (mul_nonneg bn tn) (le_max_right ..) (le_max_left ..) a b n

end OrdinaryWildThreeHalves.EvenFit.Motion
