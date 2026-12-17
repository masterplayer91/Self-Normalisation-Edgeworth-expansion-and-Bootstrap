import MixR28Weighted
import ShortTaylorTransfer
import ShortCenterMoments

/-! In the early branch a fixed fraction of Gaussian numerator increments
remain. The conditional Gaussian bound can then be averaged over the
original retained event. This part does not require Cramér damping. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

theorem early_of_horizontal (p s : ℕ) {κ K : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (regular : Horizontal p s) (L b ρ : ℝ) :
    ApproxOn (Early s) L p s q M κ K b ρ := by
  obtain ⟨D,dn,d⟩ := gaussian_reg_transfer p s kp Kp regular
  obtain ⟨U,un,h⟩ := sample_moment p (3*s) q3 m0
  refine ⟨D*U,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0] with n np
  intro _ P A std mom sp fac _ B rect i hi early
  have mb : MeasurableSet B := by
    obtain ⟨I,hI,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (hI j).measurableSet
  let m := n-(i+s)
  have mn : n ≤ 4*m := by
    have a : (n:ℝ) ≤ 4*(m:ℝ) := by
      change (n:ℝ)/4 ≤ (m:ℝ) at early
      linarith
    exact_mod_cast a
  let ν := (rawSample P n).restrict (manyBad L i)ᶜ
  let W := fun x : Rows n p => (1+‖(samplePart i x).1‖)^(3*s)
  let G := fun (x : Rows n p) (u : State p) =>
    ∫ z, accept Shield.denom B (cap s u + samplePart i x + gaussianPart A n m z) ∂stdLaw p
  have mg : Measurable (Function.uncurry G) := by
    let H := fun t : (Rows n p × State p) × Vec p =>
      accept Shield.denom B
        (cap s t.1.2 + samplePart i t.1.1 + gaussianPart A n m t.2)
    have mh : Measurable H := (accept_meas Shield.measurable mb).comp
      ((((cap_meas s).comp (measurable_snd.comp measurable_fst)).add
      ((sample_meas n i).comp (measurable_fst.comp measurable_fst))).add
      ((part_meas A n m).comp measurable_snd))
    exact (mh.stronglyMeasurable.integral_prod_right' (ν:=stdLaw p)).measurable
  obtain ⟨wi,wb⟩ := h n np i (by omega) P std mom
  have wi' : Integrable W ν := wi.integrableOn
  have wb' : (∫ x, W x ∂ν) ≤ U :=
    (setIntegral_le_integral wi (ae_of_all _ (fun x => by positivity))).trans wb
  have g (x : Rows n p) : Reg (3*s) (D*W x) (G x) :=
    d P A sp fac B mb n m np mn (by unfold m; omega) (samplePart i x)
  have a := Reg.average mg (wi'.const_mul D) g
  rw [integral_const_mul] at a
  refine ⟨_,a.enlarge (mul_le_mul_of_nonneg_left wb' dn),?_⟩
  intro u hu
  have eq : residual Shield.denom L P A B n i i m u = ∫ x, G x u ∂ν := by
    unfold G
    rw [cap_eq s u hu]
    rfl
  rw [eq,sub_self,abs_zero]
  unfold stepSize
  positivity

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.early_of_horizontal
