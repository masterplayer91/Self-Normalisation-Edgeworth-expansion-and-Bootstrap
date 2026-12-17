import SelfNormalized.Section838FouRelative
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 3200000
namespace EvenFit.One.Refit
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
open Section811

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}

/-- The real tilt of the base self-normalized row is bounded by π/2.
Scale the input projection by 1 − t·w·Aᵢⱼ/2 and reuse geometry. -/
theorem base_cap {A:Rows n k} {T t:ℝ}
    (g:Geometry A univ B T (κ/8)) (tp:0<T)
    (ts:|t|≤T/2) (θ:Vec k) (th:energy θ≤(T/2)^2)
    (i:Fin n) (w:ℝ) (hw:|w|≤B) :
    |w * project A (fun j=>θ j*(1-t/2*w*A i j)) i| ≤ 2:=by
  have small(j:Fin k): |t/2*w*A i j|≤1:=by
    let z:Vec k:=fun l=>if l=j then T else 0
    have ez:energy z≤T^2:=by simp [energy,z,ite_pow]
    have a:|A i j*T| *(2*B)≤π:=by
      simpa [project,z,mul_ite] using (g.1 z ez i (mem_univ _)).1
    rw [abs_mul,abs_of_pos tp] at a
    rw [abs_mul,abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have h:|t|/2*|w| *|A i j|≤T/4*B*|A i j|:=
      mul_le_mul_of_nonneg_right (mul_le_mul (by linarith only [ts]) hw
        (abs_nonneg w) (by positivity)) (abs_nonneg _)
    exact h.trans (by linarith only [a,Real.pi_le_four])
  have ez:energy (fun j=>θ j*(1-t/2*w*A i j))≤T^2:=by
    have u(j:Fin k):|1-t/2*w*A i j|≤2:=
      (abs_sub _ _).trans (by rw [abs_one];linarith only [small j])
    refine (sum_le_sum (s:=univ) (f:=fun j=>(θ j*(1-t/2*w*A i j))^2)
      (g:=fun j=>(θ j)^2*2^2) ?_).trans ?_
    · intro j _
      dsimp only
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (u j) 2
    · rw [←sum_mul]
      unfold energy at th
      linarith only [th]
  have b:=(g.1 _ ez i (mem_univ _)).1
  rw [abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans
    (by linarith only [b,Real.pi_le_four])

theorem sum_tilt {H:ℝ} (bn:0≤B) (hp:1≤H) (θ:Vec k) (he:energy θ≤k*H^2):
    |∑j,θ j|≤fitV k B H:=by
  have u:(∑j,θ j)^2≤k*energy θ:=by
    simpa [energy] using (sum_mul_sq_le_sq_mul_sq univ (fun _=>(1:ℝ)) θ)
  have h0:0≤H:=zero_le_one.trans hp
  have sq:(∑j,θ j)^2≤(k*H)^2:=
    u.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)).trans_eq (by ring))
  have h:|∑j,θ j|≤k*H:=by
    rw [←sq_abs] at sq
    exact le_of_sq_le_sq sq (by positivity)
  refine h.trans ?_
  unfold fitV
  refine mul_le_mul_of_nonneg_right ?_ h0
  nlinarith only [bn,Nat.cast_nonneg (α:=ℝ) k,mul_nonneg bn (Nat.cast_nonneg (α:=ℝ) k)]

end EvenFit.One.Refit
end OrdinaryWildThreeHalves
