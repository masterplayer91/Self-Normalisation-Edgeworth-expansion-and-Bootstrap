import SelfNormalized.Section829BoxMode
import SelfNormalized.Section829BoxMask
import SelfNormalized.Section829Cap
open MeasureTheory Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
set_option maxHeartbeats 1400000
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws SelfNormalized.CubeDensityChart
variable {n p:ℕ} {R:Entries p} {κ U D L η ε:ℝ} {x:Rows n p}
open SelfNormalized.Specification (correl)
variable [NeZero p] [NeZero n] {P:RowLaw p}
    {A F s T:ℝ} {w:NumSpace p→ℂ} {K:NumSpace p→ℝ}
    {χ:ScatterSpace p→ℝ} {d₀:Rows n p} {f:Rows n p→ℝ}

theorem shift_bounds
    (dp:0<D) (chart:BoxChart (correl P) η (4*D) L)
    (hd:d₀∉badScatter P n D) (cut:∀v,2*D<‖v‖→χ v=0)
    (cb:∀v,χ v∈Icc (0:ℝ) 1) (cl:∀v t,|χ v-χ t|≤A*‖v-t‖) (an:0≤A)
    (fc:∀x,f x∈Icc η (1-η)) (fl:∀x y,|f x-f y|≤F*‖nonlin x-nonlin y‖) (fn:0≤F)
    (law:KernelLaw n T w K)
    (le:1/(n:ℝ)^2≤η/(16*p)) (sh:|s|≤1/(n:ℝ)^2)
    (z:NumSpace p):
    (∀x,‖shiftedMode w χ d₀ f s z x‖≤boxPrice p (L+1)) ∧
    (∀x y,‖shiftedMode w χ d₀ f s z x-shiftedMode w χ d₀ f s z y‖≤
      boxPrice p (L+1)*(1+A+F)*‖nonlin x-nonlin y‖):=by
  let a:=fun (x:Rows n p) (i:degreeSlots p 1)=>chartWidth d₀ (f x) (shift d₀ x) i+s
  have ref:‖scatterEntry (normalizedRows d₀)-correl P‖≤D:=by
    have h:¬¬‖scatterEntry (normalizedRows d₀)-correl P‖≤D/3:=hd
    exact (not_not.mp h).trans (by linarith)
  have on (x) (hx:χ (shift d₀ x)≠0):‖shift d₀ x‖≤3*D:=by
    have h:‖shift d₀ x‖≤2*D:=le_of_not_gt (fun hh=>hx (cut _ hh))
    linarith
  have lo:0≤L:=zero_le_one.trans chart.pos
  have ma:=boxPrice_pos p (D:=L+1) (by positivity)
  have no:1≤(n:ℝ):=by exact_mod_cast NeZero.one_le
  have su:|s|≤1:=sh.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ no))
  have valid (x) (hx:χ (shift d₀ x)≠0) (i:degreeSlots p 1):a x i∈Icc 0 (L+1):=by
    have h:chartWidth d₀ (f x) (shift d₀ x) i∈Icc (η/(16*p)) L:=
      chart.range _ (boxArg_mem ref (on x hx) (fc x)) ((linearEquiv p).symm i)
    unfold a
    exact ⟨by linarith only [h.1,sh,le,neg_le_abs s],by linarith only [h.2,su,le_abs_self s]⟩
  have bound (x) (hx:χ (shift d₀ x)≠0):‖rectFourier z (a x)‖≤boxPrice p (L+1):=
    rect_uniform z (by positivity) (valid x hx)
  refine ⟨fun x=>box_mask_bound ma.le (law.bd z) (cb _) (bound x),?_⟩
  intro x y
  have d:=shift_nonlin d₀ x y
  have cd:|χ (shift d₀ x)-χ (shift d₀ y)|≤A*‖nonlin x-nonlin y‖:=
    (cl _ _).trans (mul_le_mul_of_nonneg_left d an)
  refine box_mask_move an fn ma.le (norm_nonneg _) (law.bd z) (cb _) (cb _) cd
    (bound x) (bound y) ?_
  intro hx hy
  refine rect_uniform_diff z (by positivity) (valid x hx) (valid y hy) (by positivity) ?_
  intro i
  rw [add_sub_add_right_eq_sub]
  refine (chart.joint ref (on x hx) (on y hy) (fc x) (fc y) i).trans ?_
  exact mul_le_mul (le_add_of_nonneg_right zero_le_one)
    ((add_le_add d (fl x y)).trans_eq (by ring)) (by positivity) (by positivity)

end SelfNormalized.TwoRunBounds.Pop
end
