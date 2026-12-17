import ShortGaussIntegral
/-! All Fréchet derivative orders for the family of parameterized integrals. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open scoped BigOperators Topology Matrix ContDiff
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {ι : Type*} {p : ℕ} {V : Set X}
variable [FiniteDimensional ℝ X]
variable {f g : Kernel ι X p}

variable {B : ι → Set (Vec p)} {F : ι → X → ℝ}

def Rep (V : Set X) (B : ι → Set (Vec p)) (g : Kernel ι X p) (F : ι → X → ℝ) : Prop :=
  ∃ f, Controlled V f ∧ ∀ i, ∀ t ∈ V, F i t = testIntegral B f g i t

theorem Rep.step (ho : IsOpen V) (hg : Controlled V g) (dg : Decays V g) (h : Rep V B g F) :
    (∀ i, ∀ t ∈ V, DifferentiableAt ℝ (F i) t) ∧
    ∀ v : X, Rep V B g (fun i t => fderiv ℝ (F i) t v) := by
  obtain ⟨f,hf,eq⟩ := h
  have near (i : ι) (t : X) (ht : t ∈ V) : F i =ᶠ[𝓝 t] testIntegral B f g i :=
    eventually_of_mem (ho.mem_nhds ht) (eq i)
  obtain ⟨di,sv⟩ := integral_step B ho hf hg dg
  refine ⟨fun i t ht => (di i t ht).congr_of_eventuallyEq (near i t ht),?_⟩
  intro v
  obtain ⟨Q,hq,qs⟩ := sv v
  exact ⟨Q,hq,fun i t ht => by dsimp only; rw [(near i t ht).fderiv_eq (𝕜:=ℝ),qs i t ht]⟩

theorem Rep.smooth (ho : IsOpen V) (hg : Controlled V g) (dg : Decays V g) (h : Rep V B g F)
    (i : ι) : ContDiffOn ℝ ∞ (F i) V := by
  rw [contDiffOn_infty]
  intro n
  induction n generalizing F with
  | zero => exact contDiffOn_zero.mpr (fun t ht =>
      ((h.step ho hg dg).1 i t ht).continuousAt.continuousWithinAt)
  | succ n ih =>
    obtain ⟨di,sv⟩ := h.step ho hg dg
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun t ht => (di i t ht).differentiableWithinAt,by simp,?_⟩
    rw [show fderiv ℝ (F i) = fun t => ∑ j : index X,
      fderiv ℝ (F i) t (base j) • coord j from funext fun t => splitL _]
    apply ContDiffOn.sum (f:=fun j t => fderiv ℝ (F i) t (base j) • coord j)
    intro j _
    exact (ih (sv (base j))).smul contDiffOn_const

theorem Rep.bound (ho : IsOpen V) (hg : Controlled V g) (dg : Decays V g) (h : Rep V B g F)
    (n : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ t ∈ V, ‖iteratedFDeriv ℝ n (F i) t‖ ≤ C := by
  induction n generalizing F with
  | zero =>
    obtain ⟨f,hf,eq⟩ := h
    obtain ⟨C,cp,cb⟩ := uniform_integral B hf hg dg
    refine ⟨C,cp,?_⟩
    intro i t ht
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs,eq i t ht]
    exact cb i t ht
  | succ n ih =>
    have sm := h.smooth ho hg dg
    choose C cn cb using fun j : index X => ih ((h.step ho hg dg).2 (base j))
    let T := ∑ j, C j * ‖coord j‖
    have tn : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (cn j) (norm_nonneg _)
    refine ⟨T,tn,?_⟩
    intro i t ht
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound tn
    intro m
    let P := ∏ k : Fin n, ‖m k‖
    have a (j : index X) : ‖iteratedFDeriv ℝ n (fderiv ℝ (F i)) t m (base j)‖ ≤ C j * P := by
      let L := ContinuousLinearMap.apply ℝ ℝ (base j)
      have es := ((sm i).fderiv_of_isOpen ho (m:=∞) (by simp)).contDiffAt (ho.mem_nhds ht)
      have b : ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (F i)) t‖ ≤ C j := cb j i t ht
      rw [L.iteratedFDeriv_comp_left es (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤))] at b
      apply (ContinuousMultilinearMap.le_opNorm
        (L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ (F i)) t)) m).trans
      exact mul_le_mul_of_nonneg_right b (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    apply (boundL (C:=fun j => C j * P) _ a).trans_eq
    unfold T
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_right_comm _ _ _

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.Rep.bound
