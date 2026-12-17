import MixBoundDecay
/-! Integrability and a fixed event in the moving diagonal chart. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology Matrix ContDiff

variable {p : ℕ} {κ K : ℝ}

namespace Density
variable {k : ℕ} {a C : ℝ} {f : Vec p → ℝ}

theorem exp_tail (ap : 0 < a) : Integrable (fun y : Vec p => exp (-a*‖y‖)) := by
  let m := Module.finrank ℝ (Vec p) + 1
  have hm : (Module.finrank ℝ (Vec p) : ℝ) < (m:ℝ) := by unfold m; push_cast; linarith
  let D := exp a * (m.factorial:ℝ) / a^m
  have h := (integrable_one_add_norm (E:=Vec p) (μ:=volume) hm).const_mul D
  apply h.mono' (show Measurable (fun y : Vec p => exp (-a*‖y‖)) by fun_prop).aestronglyMeasurable
  refine ae_of_all _ fun y => ?_
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),rpow_neg (by positivity : 0 ≤ 1+‖y‖),
    rpow_natCast,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have b := pow_div_factorial_le_exp (a*(1+‖y‖)) (by positivity) m
  rw [mul_pow,div_le_iff₀ (by positivity),mul_add,mul_one,exp_add] at b
  rw [neg_mul,exp_neg,inv_mul_eq_div]
  unfold D
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact le_trans (le_of_eq (mul_comm _ _)) (b.trans_eq (by ring))

theorem Fall.integrable (h : Fall k a C f) (ap : 0 < a) : Integrable f :=
  ((exp_tail ap).const_mul C).mono' h.1.continuous.measurable.aestronglyMeasurable
    (ae_of_all _ h.bound)

def offset (s : ℕ) (w u : State p) : Vec p := fun j => clamp s (u.1 j) + w.1 j
def scale (w u : State p) : Vec p := fun j => Shield.denom (u.2 j + w.2 j)
def xarg (s : ℕ) (w : State p) (y : Vec p) (u : State p) : Vec p :=
  affineIn (offset s w u) (scale w u) y
def jac (w u : State p) : ℝ := ∏ j, scale w u j
def frame (s : ℕ) (w : State p) (B : Set (Vec p)) (f : Vec p → ℝ) (u : State p) :=
  ∫ y in B, f (xarg s w y u)
def prob (s : ℕ) (w : State p) (B : Set (Vec p)) (f : Vec p → ℝ) (u : State p) :=
  jac w u * frame s w B f u

def coeffA (w v : State p) (j : Fin p) (u : State p) :=
  (deriv Shield.denom (u.2 j + w.2 j) / Shield.denom (u.2 j + w.2 j)) * v.2 j
def coeffB (s : ℕ) (w v : State p) (j : Fin p) (u : State p) :=
  coeffA w v j u * offset s w u j - deriv (clamp s) (u.1 j) * v.1 j
def Q (s : ℕ) (w : State p) (f : Vec p → ℝ) (u : State p) (y : Vec p) :=
  fderiv ℝ (fun t => f (xarg s w y t)) u

def DiffIdentity (p s : ℕ) : Prop :=
  ∀ {k : ℕ} {a C : ℝ} {f : Vec p → ℝ}, 0 < a → 0 ≤ C → Fall (k+1) a C f →
  ∀ (B : Set (Vec p)) (w : State p),
    Differentiable ℝ (prob s w B f) ∧ ∀ (v u : State p),
      dir (prob s w B f) v u =
      ∑ j, (coeffA w v j u * (prob s w B f u + prob s w B (weighted f j) u)
         + coeffB s w v j u * prob s w B (part f j) u)

theorem repr (s : ℕ) (w : State p) {B : Set (Vec p)} (mb : MeasurableSet B)
    (fm : Measurable f) (u : State p) :
    (∫ z, f z * accept Shield.denom B (cap s u + w + (z,0))) = prob s w B f u := by
  have sp (j : Fin p) : 0 < scale w u j := Shield.pos _
  have he (z : Vec p) : f z * accept Shield.denom B (cap s u + w + (z,0)) =
      (affineOut (offset s w u) (scale w u) ⁻¹' B).indicator f z := by
    have e : (fun j => (cap s u + w + (z,0)).1 j /
      Shield.denom ((cap s u + w + (z,0)).2 j)) = affineOut (offset s w u) (scale w u) z := by
      funext j
      simp [cap,offset,scale,affineOut,add_comm]
    unfold accept
    rw [e]
    simp [Set.indicator,Set.mem_preimage]
    rfl
  have ma : Measurable (affineOut (offset s w u) (scale w u)) := by
    unfold affineOut; fun_prop
  simp_rw [he]
  rw [integral_indicator (ma mb),affine_setIntegral _ _ sp _ mb _ fm,integral_const_mul]
  rfl

theorem prob_bound (s : ℕ) (w : State p) {B : Set (Vec p)} (mb : MeasurableSet B)
    (ap : 0 < a) (h : Fall k a C f) (u : State p) :
    |prob s w B f u| ≤ (∫ z : Vec p, exp (-a*‖z‖))*C := by
  rw [← repr s w mb h.1.continuous.measurable]
  let T := fun z : Vec p => accept Shield.denom B (cap s u + w + (z,0))
  have bd (z : Vec p) : |f z * T z| ≤ C*exp (-a*‖z‖) := by
    have ht : |T z| ≤ 1 := by unfold T accept Set.indicator; split <;> simp
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans (by simpa using h.bound z)
  have tm : Measurable T := by
    unfold T accept
    apply (measurable_const.indicator mb).comp
    apply measurable_pi_lambda; intro j
    exact Measurable.div (by fun_prop) (Shield.measurable.comp (by fun_prop))
  have ig := (exp_tail (p:=p) ap).const_mul C
  have hi := ig.mono' (h.1.continuous.measurable.mul tm).aestronglyMeasurable
    (ae_of_all _ (fun z => by rw [Real.norm_eq_abs]; exact bd z))
  apply abs_integral_le_integral_abs.trans
  exact (integral_mono hi.abs ig bd).trans_eq (by rw [integral_const_mul,mul_comm])

theorem arg_meas (s : ℕ) (w u : State p) : Measurable (fun y => xarg s w y u) := by
  unfold xarg affineIn; fun_prop

theorem frame_int (s : ℕ) (w u : State p) (ap : 0 < a) (h : Fall k a C f) :
    Integrable (fun y => f (xarg s w y u)) := by
  let L := ‖offset s w u‖
  have bd (y : Vec p) : ‖y‖ ≤ 2*(‖xarg s w y u‖+L) := by
    apply (pi_norm_le_iff_of_nonneg (by unfold L; positivity)).mpr
    intro i
    have h1 := norm_le_pi_norm (xarg s w y u) i
    have h2 : ‖offset s w u i‖ ≤ L := norm_le_pi_norm _ _
    have h3 := norm_add_le (xarg s w y u i) (offset s w u i)
    have e : xarg s w y u i + offset s w u i = scale w u i * y i := sub_add_cancel _ _
    rw [e,norm_mul,Real.norm_eq_abs (scale w u i),abs_of_pos (show 0 < scale w u i from Shield.pos _)] at h3
    have ge : 1/2 ≤ scale w u i := Shield.denom_ge _
    nlinarith [mul_le_mul_of_nonneg_right ge (norm_nonneg (y i))]
  have cn : 0 ≤ C := by simpa using (norm_nonneg _).trans (h.bound 0)
  apply ((exp_tail (p:=p) (a:=a/2) (by positivity)).const_mul (C*exp (a*L))).mono'
    (h.1.continuous.measurable.comp (arg_meas s w u)).aestronglyMeasurable
  refine ae_of_all _ fun y => (h.bound _).trans ?_
  rw [mul_assoc,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (by linarith [mul_le_mul_of_nonneg_left (bd y) ap.le])) cn

end Density
end SelfNormalized.FixedEndpoint.Mixed
