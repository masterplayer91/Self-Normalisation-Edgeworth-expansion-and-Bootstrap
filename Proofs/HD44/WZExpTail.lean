import HD44.WZTame
import HD44.FiniteLaplace
open Real MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Envelope
variable {E ι : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {ε C : ℝ}


theorem Small.div_exp (hf : Small r f) (m : ℕ) :
    Tame r (fun h y => Complex.exp (f h y) / (h:ℂ)^m) := by
  intro ε ep
  obtain ⟨C,cn,bd⟩ := hf.2
  let P : ℝ → E → ℂ := fun h y => ∑ i ∈ range m, (f h y)^i / (i.factorial:ℂ)
  have ps : Sep r P := by
    refine Sep.sum (range m) (F:=fun (i : ℕ) h y => (f h y)^i / (i.factorial:ℂ)) ?_
    intro i
    simp only [div_eq_mul_inv]
    exact (hf.1.pow i).mul (Sep.time r (fun _ => (i.factorial:ℂ)⁻¹))
  have ds : Sep r (fun h y => P h y / (h:ℂ)^m) := by
    simp only [div_eq_mul_inv]
    exact ps.mul (Sep.time r _)
  refine ⟨_,ds,(C/(4*ε))^m*(8^m*(m.factorial:ℝ)),by positivity,?_⟩
  filter_upwards [bd,hf.bound (show 0 < ε/2 by positivity),self_mem_nhdsWithin] with h a b hh
  have hn : h ≠ 0 := hh
  intro y
  rw [←sub_div,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  refine (div_le_div_of_nonneg_right (Complex.norm_exp_sub_sum_le_norm_mul_exp _ m)
    (by positivity : 0 ≤ |h|^m)).trans ?_
  have sz : ‖f h y‖ ≤ 4 * ε * r y ^ 2 / 8 := by linarith only [b y]
  have t := Laplace.poly_exp m (4*ε*r y^2) ‖f h y‖ (by positivity) sz
  rw [show 4*ε*r y^2/4 = ε*r y^2 by ring] at t
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left t (by positivity : 0 ≤ (C/(4*ε))^m))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (a y) m) (exp_pos _).le)
    (by positivity : 0 ≤ |h|^m)).trans_eq ?_
  rw [←mul_assoc,←mul_pow,show C/(4*ε)*(4*ε*r y^2) = C*r y^2 by field_simp; ring]
  rw [show C*|h| *r y^2 = C*r y^2*|h| by ring,mul_pow]
  field_simp; ring

end Envelope
end HD44.Six.Counts.SparseRank.Tiles
