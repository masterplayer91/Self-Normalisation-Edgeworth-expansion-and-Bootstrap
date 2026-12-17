import MixSplitInject
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ}

open ShiftedInversion (V)

theorem exp_strip_integrable (d : ℕ) : Integrable (fun z : V d => Real.exp (-(∑ i, |z i|))) := by
  have one : Integrable (fun x : ℝ => exp (-|x|)) := by
    have a : IntegrableOn (fun x : ℝ => exp (-|x|)) (Set.Ioi 0) := by
      apply (integrableOn_exp_neg_Ioi 0).congr_fun _ measurableSet_Ioi
      intro x hx
      simp [abs_of_pos (show 0 < x from hx)]
    have b : IntegrableOn (fun x : ℝ => exp (-|x|)) (Set.Iic 0) := by
      apply (integrableOn_exp_Iic 0).congr_fun _ measurableSet_Iic
      intro x hx
      simp [abs_of_nonpos (show x ≤ 0 from hx)]
    simpa using (b.union a)
  have e : (fun z : V d => exp (-(∑ i, |z i|))) = fun z : V d => ∏ i, exp (-|z i|) := by
    funext z
    rw [← Real.exp_sum,Finset.sum_neg_distrib]
  rw [e]
  exact Integrable.fintype_prod (f:=fun _ : Fin d => fun x : ℝ => exp (-|x|)) (fun _ => one)

private theorem exp_strip_all (d : ℕ) : ∃ C:ℝ, 0<C ∧ ∀ i j:Fin d, j ≠ i → ∀ g:ℝ→ℝ,
    Measurable g → ∀ ε:ℝ,0≤ε →
    (∫ z : V d in {z| |z i - g (z j)| ≤ ε}, Real.exp (-(∑ i, |z i|))) ≤ C*ε := by
  cases d with
  | zero => exact ⟨1,one_pos,fun i => Fin.elim0 i⟩
  | succ n =>
    let D := fun y : V n => exp (-(∑ i, |y i|))
    have d0 : 0 ≤ ∫ y, D y := integral_nonneg (fun _ => (exp_pos _).le)
    refine ⟨2*(∫ y, D y)+1, by positivity, ?_⟩
    intro i j hj g mg ε he
    obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hj
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm
    have mp : MeasurePreserving e (volume.prod volume) volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm _
    let S := {z : V (n+1) | |z i - g (z (i.succAbove k))| ≤ ε}
    have ms : MeasurableSet S :=
      measurableSet_le ((measurable_pi_apply i).sub (mg.comp (measurable_pi_apply (i.succAbove k)))).abs measurable_const
    let F := S.indicator (fun z : V (n+1) => exp (-(∑ i, |z i|)))
    have fi : Integrable F := (exp_strip_integrable _).indicator ms
    have gi : Integrable (fun t => F (e t)) (volume.prod volume) := (mp.integrable_comp fi.aestronglyMeasurable).mpr fi
    rw [← integral_indicator ms]
    change (∫z,F z) ≤ _
    rw [← mp.integral_comp e.measurableEmbedding F, integral_prod_symm _ gi]
    refine (integral_mono gi.integral_prod_right ((exp_strip_integrable n).const_mul (2*ε)) ?_).trans ?_
    · intro y
      let I := Set.Icc (g (y k)-ε) (g (y k)+ε)
      have mi : MeasurableSet I := measurableSet_Icc
      have hi : Integrable (I.indicator (fun _ => D y)) :=
        (integrable_indicator_iff mi).mpr (integrableOn_const.mpr (Or.inr (by simp [I])))
      refine (integral_mono_of_nonneg (ae_of_all _ fun x =>
        Set.indicator_nonneg (s:=S) (f:=fun z : V (n+1) => exp (-(∑ i, |z i|)))
          (fun _ _ => (exp_pos _).le) (e (x,y))) hi ?_).trans ?_
      · refine ae_of_all _ (fun x => ?_)
        have val : e (x,y) i = x :=
          Fin.insertNth_apply_same (α:=fun _ : Fin (n+1) => ℝ) i x y
        have oth (l:Fin n) : e (x,y) (i.succAbove l) = y l :=
          Fin.insertNth_apply_succAbove (α:=fun _ : Fin (n+1) => ℝ) i x y l
        dsimp only
        by_cases hx : e (x,y) ∈ S
        · have hx' : |e (x,y) i - g (e (x,y) (i.succAbove k))| ≤ ε := hx
          rw [val, oth] at hx'
          have xi : x ∈ I := by
            constructor <;> linarith [(abs_le.mp hx').1,(abs_le.mp hx').2]
          rw [Set.indicator_of_mem hx,Set.indicator_of_mem xi,Fin.sum_univ_succAbove _ i,val]
          simp_rw [oth]
          apply exp_le_exp.mpr
          linarith [abs_nonneg x]
        · rw [Set.indicator_of_not_mem hx]
          exact Set.indicator_nonneg (fun _ _ => (exp_pos _).le) _
      · rw [integral_indicator mi,setIntegral_const, smul_eq_mul]
        unfold I
        rw [Real.volume_real_Icc,max_eq_left (by linarith)]
        unfold D
        ring_nf
        exact le_rfl
    · rw [integral_const_mul]
      unfold D
      linarith

theorem exp_strip (p : ℕ) : ∃ C:ℝ, 0<C ∧ ∀ (j:Fin p) (g:ℝ→ℝ) (_mg:Measurable g) (ε:ℝ),
    0≤ε → (∫ z : V (p+p) in {z| |z (Fin.castAdd p j) - g (z (Fin.natAdd p j))| ≤ ε},
      Real.exp (-(∑ i, |z i|))) ≤ C*ε := by
  obtain ⟨C,cp,core⟩:=exp_strip_all (p+p)
  refine ⟨C,cp,fun j g mg ε e0 => core (Fin.castAdd p j) (Fin.natAdd p j) ?_ g mg ε e0⟩
  intro h
  have hk := congrArg Fin.val h
  simp at hk
  omega

#print axioms exp_strip
end SelfNormalized.FixedEndpoint.Mixed
