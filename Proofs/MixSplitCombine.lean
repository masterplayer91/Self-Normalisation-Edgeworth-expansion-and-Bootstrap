import MixBoundFrame
import ShortCenterScalars
import ShortCenterOps
import MixSplitBasic
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

namespace Density

private theorem reg_value (k : ℕ) {B x : ℝ} (hx : |x| ≤ B) :
    Reg k B (fun _ : State p => x) := by
  cases k with
  | zero => exact ⟨measurable_const,fun _ => hx⟩
  | succ k =>
    refine ⟨fun _ => hx,differentiable_const _,fun v => ?_⟩
    have eq : dir (fun _ : State p => x) v = fun _ => 0 := by funext z; simp [dir]
    rw [eq]
    exact (Reg.const_zero p k).mono (mul_nonneg ((abs_nonneg _).trans hx) (norm_nonneg _))

private theorem reg_coeff (p s k : ℕ) :
    ∃ A E : ℝ, 0 ≤ A ∧ 0 ≤ E ∧ ∀ (w v : State p) (i : Fin p),
    Reg k (A*‖v‖) (coeffA w v i) ∧
    Reg k (E*‖v‖*(1+‖w.1‖)) (coeffB s w v i) := by
  obtain ⟨H,h1,sc⟩ := scalar_reg p s k
  let A := (2:ℝ)^k*H
  have ap : 0 ≤ A := by unfold A; positivity
  refine ⟨A,2^k*A*(H+1) + A,ap,by positivity,?_⟩
  intro w v i
  obtain ⟨r,ds,dd⟩ := sc w i
  have g1 := reg_value (p:=p) k (x:=v.1 i) (B:=‖v‖)
    ((norm_le_pi_norm v.1 i).trans (norm_fst_le v))
  have g2 := reg_value (p:=p) k (x:=v.2 i) (B:=‖v‖)
    ((norm_le_pi_norm v.2 i).trans (norm_snd_le v))
  have ra : Reg k (A*‖v‖) (coeffA w v i) := dd.mul g2
  have ro : Reg k ((H+1)*(1+‖w.1‖)) (fun u => offset s w u i) := by
    apply (r.add (reg_value (p:=p) k (x:=w.1 i) (B:=‖w.1‖) (norm_le_pi_norm w.1 i))).mono
    nlinarith [norm_nonneg w.1]
  have rc : Reg k (A*‖v‖*(1+‖w.1‖)) (fun u : State p => deriv (clamp s) (u.1 i) * v.1 i) := by
    apply (ds.mul g1).mono
    exact le_mul_of_one_le_right (by positivity) (by simp)
  refine ⟨ra,((ra.mul ro).sub rc).mono ?_⟩
  apply le_of_eq
  ring

private theorem meas_prob (s : ℕ) (w : State p) {B : Set (Vec p)} (mb : MeasurableSet B)
    {f : Vec p → ℝ} (fm : Measurable f) : Measurable (prob s w B f) := by
  let G := fun z : State p × Vec p => f z.2 * accept Shield.denom B (cap s z.1 + w + (z.2,0))
  have mg : Measurable G := (fm.comp measurable_snd).mul ((accept_meas Shield.measurable mb).comp
    (((cap_meas s).comp measurable_fst |>.add_const w).add (measurable_snd.prodMk measurable_const)))
  have eq : prob s w B f = fun u => ∫ z, G (u,z) := funext (fun u => (repr s w mb fm u).symm)
  rw [eq]
  exact (mg.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

private def tailCost (p : ℕ) (a : ℝ) : ℝ := ∫ z : Vec p, exp (-a*‖z‖)

private theorem tailCost_nonneg (p : ℕ) (a : ℝ) : 0 ≤ tailCost p a :=
  integral_nonneg (fun _ => (exp_pos _).le)

set_option maxHeartbeats 750000 in
theorem reg_fall (p s m : ℕ) (a : ℝ) (ap : 0 < a) (di : DiffIdentity p s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {C : ℝ}, 0 ≤ C → ∀ (f : Vec p → ℝ), Fall m a C f →
    ∀ B : Set (Vec p), MeasurableSet B → ∀ w : State p,
      Reg m (D*C*(1+‖w.1‖)^m) (prob s w B f) := by
  induction m generalizing a with
  | zero =>
    refine ⟨tailCost p a,tailCost_nonneg p a,?_⟩
    intro C _ f hf B mb w
    rw [pow_zero,mul_one]
    exact ⟨meas_prob s w mb hf.1.continuous.measurable,prob_bound s w mb ap hf⟩
  | succ k ih =>
    obtain ⟨D,d0,r⟩ := ih (a/2) (by positivity)
    obtain ⟨A,E,a0,e0,co⟩ := reg_coeff p s k
    let T := (2:ℝ)^k * (1+2/a)
    have t0 : 0 ≤ T := by unfold T; positivity
    let J := 2^k*A*(D+D*T) + 2^k*E*D
    have j0 : 0 ≤ J := by unfold J; positivity
    let K := tailCost p a + (p:ℝ)*J
    have q0 := tailCost_nonneg p a
    refine ⟨K,by unfold K; positivity,?_⟩
    intro C cn f hf B mb w
    have df := di ap cn hf B w
    have one : 1 ≤ 1+‖w.1‖ := by simp
    refine ⟨?_,df.1,?_⟩
    · intro u
      apply (prob_bound s w mb ap hf u).trans
      have hK : tailCost p a ≤ K := le_add_of_nonneg_right (by positivity)
      exact (mul_le_mul_of_nonneg_right hK cn).trans
        (le_mul_of_one_le_right (mul_nonneg (q0.trans hK) cn) (one_le_pow₀ one))
    intro v
    let F : Fin p → State p → ℝ := fun i u =>
      coeffA w v i u * (prob s w B f u + prob s w B (weighted f i) u)
        + coeffB s w v i u * prob s w B (part f i) u
    have he : dir (prob s w B f) v = fun u => ∑ i, F i u := funext (df.2 v)
    rw [he]
    have rF (i : Fin p) : Reg k (J*C*(1+‖w.1‖)^(k+1)*‖v‖) (F i) := by
      obtain ⟨ra,rb⟩ := co w v i
      have rf := r cn f (hf.reduce.half ap cn) B mb w
      have rg := r (C:=T*C) (by positivity) _ (hf.weighted ap cn i) B mb w
      have rp := r cn _ ((hf.part i).half ap cn) B mb w
      have rn := rf.add rg
      have rn' := rn.mono (le_mul_of_one_le_right rn.nonneg one)
      apply ((ra.mul rn').add (rb.mul rp)).mono
      unfold J
      rw [pow_succ (1+‖w.1‖)]
      apply le_of_eq
      ring
    apply (Reg.sum F rF).mono
    have hK : (p:ℝ)*J ≤ K := le_add_of_nonneg_left q0
    apply le_trans (b:=((p:ℝ)*J)*C*(1+‖w.1‖)^(k+1)*‖v‖)
    · apply le_of_eq; ring
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK cn) (by positivity)) (norm_nonneg _)

end Density

end SelfNormalized.FixedEndpoint.Mixed

#print axioms SelfNormalized.FixedEndpoint.Mixed.Density.reg_fall
