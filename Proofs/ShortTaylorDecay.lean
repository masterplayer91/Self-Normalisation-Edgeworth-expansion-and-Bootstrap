import ShortTaylorHermite
/-! Uniform exponential decay of all derivative orders of the Gaussian densities. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set ProbabilityTheory
open GaussianOrthant (bil)
open Curve (Datum Z normalizer_uniform qnonneg)
open Short (index base coord splitL boundL)
open scoped BigOperators Topology Matrix ContDiff
variable {p s k n m : ℕ} {κ K : ℝ}

namespace Hermite

def Rep (F : Datum p κ K → Vec p → ℝ) : Prop :=
  ∃ f, Poly f ∧ F = fun i y => f i y * exp (expo i y)

variable {F : Datum p κ K → Vec p → ℝ}

theorem Rep.smooth (hf : Rep F) (i : Datum p κ K) : ContDiff ℝ ∞ (F i) := by
  obtain ⟨f,h,rfl⟩ := hf
  exact (h.smooth i).mul (expo_poly.smooth i).exp

theorem Rep.step (hf : Rep F) (v : Vec p) :
    Rep (fun i y => fderiv ℝ (F i) y v) := by
  obtain ⟨f,h,rfl⟩ := hf
  refine ⟨_,(h.diff v).add (h.mul (expo_poly.diff v)),?_⟩
  funext i y
  dsimp only
  rw [(((h.smooth i).differentiable (by simp) y).hasFDerivAt.mul
    ((expo_poly.smooth i).differentiable (by simp) y).hasFDerivAt.exp).fderiv]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem norm_est (a : ℝ) (ap : 0 < a) (y : Vec p) : ‖y‖ ≤ a * qsize y + (4*a)⁻¹ := by
  have yn := qnonneg y
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  rw [Real.norm_eq_abs]
  have sq : (y j)^2 ≤ qsize y :=
    Finset.single_le_sum (fun k _ => sq_nonneg (y k)) (Finset.mem_univ j)
  have ab : |y j| ≤ a*(y j)^2+(4*a)⁻¹ := by
    have z := sq_nonneg (2*a*|y j|-1)
    have h4 : 0 < 4*a := by positivity
    rw [← sub_le_iff_le_add', inv_eq_one_div, le_div_iff₀ h4, ←sq_abs (y j)]
    nlinarith
  exact ab.trans (add_le_add (mul_le_mul_of_nonneg_left sq ap.le) le_rfl)

theorem Rep.zero (Kp : 0 < K) (hf : Rep F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, |F i y| ≤ C * exp (-‖y‖) := by
  obtain ⟨f,h,rfl⟩ := hf
  let a := K⁻¹ / 4
  have ap : 0 < a := by unfold a; positivity
  obtain ⟨C,cn,hc⟩ := h.envelope a ap
  refine ⟨C * exp ((4*a)⁻¹),by positivity,?_⟩
  intro i y
  dsimp only
  rw [abs_mul,abs_of_pos (exp_pos _)]
  apply (mul_le_mul_of_nonneg_right (hc i y) (exp_pos _).le).trans
  rw [mul_assoc,mul_assoc,← Real.exp_add,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ cn
  apply Real.exp_le_exp.mpr
  have low : expo i y ≤ -(2*a) * qsize y := by
    unfold expo a
    linarith only [i.lower y]
  linarith only [norm_est a ap y,low]

theorem Rep.bound (Kp : 0 < K) (hf : Rep F) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i y, ‖iteratedFDeriv ℝ n (F i) y‖ ≤ C * exp (-‖y‖) := by
  induction n generalizing F with
  | zero =>
    obtain ⟨C,cp,cb⟩ := hf.zero Kp
    refine ⟨C,cp,?_⟩
    intro i y
    rw [norm_iteratedFDeriv_zero,Real.norm_eq_abs]
    exact cb _ _
  | succ n ih =>
    choose C cn cb using fun j : index (Vec p) => ih (hf.step (base j))
    let T := ∑ j, C j * ‖coord j‖
    have tn : 0 ≤ T := Finset.sum_nonneg fun j _ => mul_nonneg (cn j) (norm_nonneg _)
    refine ⟨T,tn,?_⟩
    intro i y
    rw [← norm_iteratedFDeriv_fderiv]
    apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
    intro m
    let P := ∏ k : Fin n, ‖m k‖
    have a (j : index (Vec p)) :
        ‖iteratedFDeriv ℝ n (fderiv ℝ (F i)) y m (base j)‖ ≤ C j * exp (-‖y‖) * P := by
      let L := ContinuousLinearMap.apply ℝ ℝ (base j)
      have es := ((hf.smooth i).fderiv_right (m:=∞) (by simp)).contDiffAt (x:=y)
      have b : ‖iteratedFDeriv ℝ n (L ∘ fderiv ℝ (F i)) y‖ ≤ C j * exp (-‖y‖) := cb j i y
      rw [L.iteratedFDeriv_comp_left es (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤))] at b
      apply (ContinuousMultilinearMap.le_opNorm
        (L.compContinuousMultilinearMap (iteratedFDeriv ℝ n (fderiv ℝ (F i)) y)) m).trans
      exact mul_le_mul_of_nonneg_right b (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    apply (boundL (C:=fun j => C j * exp (-‖y‖) * P) _ a).trans_eq
    unfold T P
    rw [Finset.sum_mul,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring

def density (i : Datum p κ K) (y : Vec p) : ℝ := shape i.H y / Z i

theorem density_rep (p : ℕ) (kp : 0 < κ) (Kp : 0 < K) :
    Rep (density (p:=p) (κ:=κ) (K:=K)) := by
  refine ⟨_,Poly.const (fun i => (Z i)⁻¹) (normalizer_uniform p kp Kp),?_⟩
  funext i y
  rw [density,div_eq_mul_inv,mul_comm]
  rfl

theorem density_bound (p s : ℕ) (kp : 0 < κ) (Kp : 0 < K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i : Datum p κ K, ContDiff ℝ (↑s) (density i) ∧
      ∀ j ≤ s, ∀ y, ‖iteratedFDeriv ℝ j (density i) y‖ ≤ C * exp (-‖y‖) := by
  have h := density_rep p kp Kp
  choose C cn b using h.bound Kp
  let D := ∑ j ∈ Finset.range (s+1), C j
  refine ⟨D,Finset.sum_nonneg (fun j _ => cn j),?_⟩
  intro i
  refine ⟨(h.smooth i).of_le (WithTop.coe_le_coe.mpr (le_top : (s:ℕ∞) ≤ ⊤)),?_⟩
  intro j js y
  exact (b j i y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun l _ => cn l) (Finset.mem_range.mpr (by omega))) (exp_pos _).le)

end Hermite
end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.Hermite.density_bound
