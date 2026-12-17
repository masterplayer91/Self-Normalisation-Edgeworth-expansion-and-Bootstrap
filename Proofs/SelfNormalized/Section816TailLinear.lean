import SelfNormalized.Section816TailDesign
import SelfNormalized.Section814ErrAssembly
open Real MeasureTheory ProbabilityTheory Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 1600000

theorem lin_uniform {D B:ℝ} (dn:0≤D) (bn:0≤B) :
    ∃ c : ℝ, 0<c ∧ ∀{n:ℕ} (ν:ProbabilityMeasure ℝ),weightClass ν B →
    ∀a:Vec n,(∀i, |a i|≤D) →
      (sample ν n).real {w | n/8 < |linW a w|} ≤ 2*exp (-(c*n)) := by
  have hs : Tendsto (fun θ : ℝ => θ*D*B) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun x:ℝ=>x*D*B) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
  have hq : Tendsto (fun θ : ℝ => θ/2*D^2+θ^2*B^3*D^3) (𝓝[>] 0) (𝓝 0) := by
    have h : Continuous (fun θ:ℝ=>θ/2*D^2+θ^2*B^3*D^3) := by fun_prop
    simpa [ContinuousWithinAt] using h.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)
  obtain ⟨θ,tp,small,price⟩ := ((show ∀ᶠ θ:ℝ in 𝓝[>] 0,0<θ from self_mem_nhdsWithin).and
    ((hs.eventually (gt_mem_nhds zero_lt_one)).and
     (hq.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num))))).exists
  change 0<θ at tp
  refine ⟨θ/16,by positivity,?_⟩
  intro n ν hw a cap
  have hτ (i) : |θ * a i| * B ≤ 1 := by
    rw [abs_mul,abs_of_pos tp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cap i) tp.le) bn).trans small.le
  have hτ' (i) : |-θ * a i| * B ≤ 1 := by rw [neg_mul,abs_neg]; exact hτ i
  have r := tiltNorm_prod_le hw bn θ a hτ
  have l := tiltNorm_prod_le hw bn (-θ) a hτ'
  simp only [abs_neg,neg_sq,abs_of_pos tp] at l r
  have h2 : ∑i, a i ^2 ≤ (n:ℝ)*D^2 := by
    simpa using sum_le_sum (s:=Finset.univ) fun i _=>pow_le_pow_left₀ (abs_nonneg _) (cap i) 2
  have h3 : ∑i, |a i| ^3 ≤ (n:ℝ)*D^3 := by
    simpa using sum_le_sum (s:=Finset.univ) fun i _=>pow_le_pow_left₀ (abs_nonneg _) (cap i) 3
  have e : θ^2/2*(∑i,a i^2)+θ^3*B^3*(∑i,|a i|^3) ≤ θ*n/16 := by
    apply (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ θ^2/2))
      (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ θ^3*B^3))).trans
    nlinarith only [mul_le_mul_of_nonneg_left price.le (show 0 ≤ θ*(n:ℝ) by positivity)]
  have a₁ := r.trans (exp_le_exp.mpr e)
  have a₂ := l.trans (exp_le_exp.mpr e)
  apply (lin_tail ν hw a tp.le).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add a₁ a₂) (exp_pos _).le).trans_eq
  rw [←two_mul,mul_left_comm,←exp_add];congr 2;ring

theorem trim_cap {H:ℝ} (hp:0≤H) (x:Rows n p) (j:Fin p) (i:Fin n) :
    |trim x j H i|≤2*(1+H) := by
  unfold trim;split
  · next hi => exact (design_le x j i).trans (by linarith)
  · rw [abs_zero]; positivity

end OrdinaryWildThreeHalves.Section811.Tail
