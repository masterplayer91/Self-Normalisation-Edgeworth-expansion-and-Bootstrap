import ShortGaussBasis
import MixBoundDefs
/-! Polynomial factors of Gaussian densities under repeated Fréchet differentiation. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set ProbabilityTheory
open GaussianOrthant (bil)
open Curve (Datum Z normalizer_uniform qnonneg)
open Short (index base coord splitL boundL)
open scoped BigOperators Topology Matrix ContDiff
variable {p s k n m : ℕ} {κ K : ℝ}

namespace Hermite

inductive Poly : (Datum p κ K → Vec p → ℝ) → Prop
  | const (f : Datum p κ K → ℝ) (b : ∃ c : ℝ, ∀ i, |f i| ≤ c) : Poly (fun i _ => f i)
  | proj (j : Fin p) : Poly (fun _ y => y j)
  | add {f g} (hf : Poly f) (hg : Poly g) : Poly (fun i y => f i y + g i y)
  | mul {f g} (hf : Poly f) (hg : Poly g) : Poly (fun i y => f i y * g i y)

variable {f g : Datum p κ K → Vec p → ℝ}

theorem Poly.scalar (c : ℝ) : Poly (p:=p) (κ:=κ) (K:=K) (fun _ _ => c) :=
  Poly.const _ ⟨|c|,fun _ => le_rfl⟩

theorem Poly.neg (hf : Poly f) : Poly (fun i y => -f i y) := by
  simpa only [neg_one_mul] using (Poly.scalar (-1)).mul hf

theorem Poly.sum {ι : Type*} (s : Finset ι) (a : ι → Datum p κ K → Vec p → ℝ)
    (h : ∀ i, Poly (a i)) : Poly (fun d y => ∑ i ∈ s, a i d y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Poly.scalar (p:=p) (κ:=κ) (K:=K) 0)
  | @insert j s hj ih => simpa only [Finset.sum_insert hj] using (h j).add ih

theorem Poly.smooth (hf : Poly f) (d : Datum p κ K) : ContDiff ℝ ∞ (f d) := by
  induction hf with
  | const => exact contDiff_const
  | proj j => exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin p => ℝ) j).contDiff
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh

theorem Poly.envelope (hf : Poly f) (a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, |f i y| ≤ C * exp (a * qsize y) := by
  have h : Short.Controlled (Set.univ : Set ℝ) (fun i _ y => f i y) := by
    induction hf with
    | const c b => exact Short.Controlled.constant c b
    | proj j => exact Short.Controlled.spatial j
    | add _ _ ih jh => exact ih.add jh
    | mul _ _ ih jh => exact ih.mul jh
  obtain ⟨C,cn,b⟩ := h.envelope a ha
  exact ⟨C,cn,fun i y => b i 0 (Set.mem_univ _) y⟩

theorem Poly.diff (hf : Poly f) (v : Vec p) :
    Poly (fun i y => fderiv ℝ (f i) y v) := by
  induction hf with
  | const a _ =>
    simpa using (Poly.scalar (p:=p) (κ:=κ) (K:=K) 0)
  | proj j =>
    let L : Vec p →L[ℝ] ℝ := ContinuousLinearMap.proj j
    change Poly (fun _ y => fderiv ℝ L y v)
    simpa only [ContinuousLinearMap.fderiv] using (Poly.scalar (p:=p) (κ:=κ) (K:=K) (L v))
  | @add f g hf hg ih jh =>
    have e (i : Datum p κ K) (y : Vec p) :
        fderiv ℝ (fun x => f i x + g i x) y v =
        fderiv ℝ (f i) y v + fderiv ℝ (g i) y v := by
      rw [(((hf.smooth i).differentiable (by simp) y).hasFDerivAt.add
        ((hg.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv]
      rfl
    simp_rw [e]
    exact ih.add jh
  | @mul f g hf hg ih jh =>
    have e (i : Datum p κ K) (y : Vec p) :
        fderiv ℝ (fun x => f i x * g i x) y v =
        f i y * fderiv ℝ (g i) y v + g i y * fderiv ℝ (f i) y v := by
      rw [(((hf.smooth i).differentiable (by simp) y).hasFDerivAt.mul
        ((hg.smooth i).differentiable (by simp) y).hasFDerivAt).fderiv]
      rfl
    simp_rw [e]
    exact (hf.mul jh).add (hg.mul ih)

def expo (i : Datum p κ K) (y : Vec p) := -(bil i.H y y)/2

theorem expo_poly : Poly (p:=p) (κ:=κ) (K:=K) expo := by
  have h : Poly (fun (i : Datum p κ K) y => bil i.H y y) := by
    unfold bil
    apply Poly.sum Finset.univ (fun j (i : Datum p κ K) y => ∑ l, y j * (i.H j l * y l))
    intro j
    apply Poly.sum Finset.univ (fun l (i : Datum p κ K) y => y j * (i.H j l * y l))
    intro l
    exact (Poly.proj j).mul ((Poly.const (fun i : Datum p κ K => i.H j l)
      ⟨κ⁻¹, fun i => i.entries j l⟩).mul (Poly.proj l))
  unfold expo
  simp only [div_eq_mul_inv]
  exact h.neg.mul (Poly.scalar _)

end Hermite
end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.Hermite.Poly.diff
