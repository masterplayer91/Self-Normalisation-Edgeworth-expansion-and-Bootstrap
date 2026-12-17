import MixR28Slice
/-! Integrate the horizontal conditional derivative estimate over the
remaining coordinates of the physical-space density. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix Topology
variable {p n s k : ℕ} {C M Q q : ℝ} {F : State p → ℝ}

def appendEquiv (p : ℕ) : State p ≃ᵐ Vec (p+p) :=
  (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p => ℝ)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (p+p) => ℝ) finSumFinEquiv)

theorem append_vol (p : ℕ) : MeasurePreserving (appendEquiv p) :=
  (volume_measurePreserving_piCongrLeft (fun _ : Fin (p+p) => ℝ) finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin p ⊕ Fin p => ℝ))

theorem append_eq (x y : Vec p) : appendEquiv p (x,y) = Fin.append x y := by
  let t := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p => ℝ)).symm (x,y)
  have eq (i : Fin p ⊕ Fin p) : appendEquiv p (x,y) (finSumFinEquiv i) = t i :=
    MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ => ℝ) finSumFinEquiv t i
  funext i
  refine Fin.addCases (m:=p) (n:=p) ?_ ?_ i
  · intro j; rw [Fin.append_left]; exact eq (Sum.inl j)
  · intro j; rw [Fin.append_right]; exact eq (Sum.inr j)

theorem slice_integral {f : Vec (p+p) → ℝ} (hi : Integrable f) :
    (∫ z, f z) = ∫ y, ∫ x, f (Fin.append (x : Vec p) (y : Vec p)) := by
  have h := append_vol p
  have i := (h.integrable_comp hi.aestronglyMeasurable).mpr hi
  rw [← h.integral_comp (appendEquiv p).measurableEmbedding f]
  have a := integral_prod_symm (f ∘ appendEquiv p) i
  simp only [Function.comp_apply,append_eq] at a
  exact a

theorem accept_integrable {f : Vec (p+p) → ℝ} (hf : Smooth.Strong k C f) (n : ℕ)
    {B : Set (Vec p)} (mb : MeasurableSet B) (w : State p) :
    Integrable (fun z => f z * accept Shield.denom B (w + inject n z)) := by
  have m : Measurable (fun z => f z * accept Shield.denom B (w + inject n z)) := hf.1.continuous.measurable.mul
    ((accept_meas Shield.measurable mb).comp (measurable_const.add (inject_meas (p:=p) n)))
  apply ((decay_int (p+p)).const_mul C).mono' m.aestronglyMeasurable
  refine ae_of_all _ fun z => ?_
  rw [Real.norm_eq_abs,abs_mul]
  have b := hf.2 0 (Nat.zero_le _) z
  rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs] at b
  exact (mul_le_of_le_one_right (abs_nonneg _) (accept_bound _ _ _)).trans b

def Horizontal (p s : ℕ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ {C' : ℝ}, 0 ≤ C' →
    ∀ f : Vec p → ℝ, ContDiff ℝ (↑(3*s:ℕ)) f →
    (∀ k ≤ 3*s, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ C' * exp (-‖x‖)) →
    ∀ B : Set (Vec p), MeasurableSet B → ∀ w : State p,
    Reg (3*s) (D*C'*(1+‖w.1‖)^(3*s))
      (fun u => ∫ z, f z * accept Shield.denom B (cap s u + w + (z,0)))

theorem sliced_of_horizontal (p s : ℕ) (cn : 0 ≤ C) (ha : Horizontal p s) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (f : Vec (p+p) → ℝ), Smooth.Strong (3*s) C f →
      ∀ B : Set (Vec p), MeasurableSet B → ∀ n : ℕ, ∀ w : State p,
      Reg (3*s) (D*(1+‖w.1‖)^(3*s))
        (fun u => ∫ z, f z * accept Shield.denom B (cap s u + w + inject n z)) := by
  obtain ⟨K,kn,h⟩ := ha
  let A := fun y : Vec p => K*(C*decay y)
  have ai : Integrable A := ((decay_int p).const_mul C).const_mul K
  have an (y : Vec p) : 0 ≤ A y := by unfold A decay; positivity
  refine ⟨∫ y, A y,integral_nonneg an,?_⟩
  intro f hf B mb n w
  let T := fun (y : Vec p) => w + ((0:Vec p), stepSize n • y)
  let G := fun (y : Vec p) (u : State p) =>
    ∫ x, f (Fin.append (x : Vec p) y) * accept Shield.denom B (cap s u + T y + (x,0))
  have eq (u : State p) :
      (∫ z, f z * accept Shield.denom B (cap s u + w + inject n z)) = ∫ y, G y u := by
    rw [slice_integral (accept_integrable hf n mb (cap s u + w))]
    apply integral_congr_ae; apply ae_of_all; intro y
    apply integral_congr_ae; apply ae_of_all; intro x
    have e : cap s u + w + inject n (Fin.append x y) = cap s u + T y + (x,0) := by
      ext j <;> simp only [T,inject,Prod.fst_add,Prod.snd_add,Pi.add_apply,Fin.append_left,Fin.append_right] <;> simp [add_assoc]
    dsimp only
    rw [e]
  have gm : Measurable (Function.uncurry G) := by
    let H := fun z : (Vec p × State p) × Vec p =>
      f (appendEquiv p (z.2,z.1.1)) *
        accept Shield.denom B (cap s z.1.2 + T z.1.1 + (z.2,0))
    have mt : Measurable T := by unfold T; fun_prop
    have a : Measurable H := (hf.1.continuous.measurable.comp ((appendEquiv p).measurable.comp
      (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))).mul
      ((accept_meas Shield.measurable mb).comp (((cap_meas s).comp
      (measurable_snd.comp measurable_fst)).add (mt.comp (measurable_fst.comp measurable_fst)) |>.add
      (measurable_snd.prodMk measurable_const)))
    have e : Function.uncurry G = fun z => ∫ x, H (z,x) := by
      funext z
      simp only [Function.uncurry,G,H,append_eq]
    rw [e]
    exact a.stronglyMeasurable.integral_prod_right'.measurable
  have per (y : Vec p) : Reg (3*s) (A y * (1+‖w.1‖)^(3*s)) (G y) := by
    obtain ⟨cf,bf⟩ := strong_slice cn hf y
    have v := h (mul_nonneg cn (exp_pos _).le) _ cf bf B mb (T y)
    have t : (T y).1 = w.1 := add_zero _
    rw [t] at v
    exact v
  have a := Reg.average gm (ai.mul_const ((1+‖w.1‖)^(3*s))) per
  rw [integral_mul_const] at a
  convert a using 1
  exact funext eq

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.sliced_of_horizontal
