import Row28Continuous
import ShortCenterGeometry
/-! One step of the compensated mixed Taylor identity. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter RowCoefficient
open scoped BigOperators Topology Matrix ContDiff ENNReal
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def mean28 (i : Fin r) (f : Choices r → ℝ) (w : Choices r) :=
  ((∫ a : Seg, f (upd i true (w,a)) ∂segμ) +
   (∫ a : Seg, f (upd i false (w,a)) ∂segμ)) / 2

theorem obs_step28 (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (sm : ContDiffOn ℝ ∞ (H (r:=r) A B) U) (hn : 2*r ≤ n) (np : 0 < n)
    (x : Rows r p) (i : Fin r) (l : List (Fin r)) (D : List (Fin r × Fin p))
    (S : Finset (Fin r)) (ni : i ∉ l) (ns : i ∉ S) (dis : ∀ j ∈ l, j ∉ S) (w : Choices r) :
    stepSize n ^ 2 * mean28 i (obs28 (H A B) (i::l) n x D S) w =
    obs28 (H A B) l n x D (insert i S) w - obs28 (H A B) l n x D S w -
      stepSize n * ∑ j, x i j * obs28 (H A B) l n x ((i,j)::D) S w := by
  letI := seg_prob
  let h := stepSize n
  let Y := clip n x
  let W := delta28 n x
  let vs := vs28 l Y W w
  let ds := vs ++ slotD D
  let z := zclip n x S + h • pos28 l Y w
  let v := v28 Y i
  let d := d28 W i
  let c := coeff28 l w
  let f := dirs (H A B) ds
  have hz : z ∈ U := path_mem hn np x S l w dis
  have zi : (z i).1 = 0 := by
    simp [z,zclip_apply,ns,pos28,ni]
  have lin : dir v f z = (∑ j, x i j * dir (e i j) f z) + h * dir d f z :=
    row_linear A B sm i ds (off28 ni Y W w D) z hz zi n x np
  have eq := integral28 (dirs_smooth _ sm ds) z v h (interval_mem hn np x S l w dis i ni ns)
  have yes (a : Seg) : obs28 (H A B) (i::l) n x D S (upd i true (w,a)) =
      (2*c) * ((1-a.val) * dir v (dir v f) (z+(a.val*h) • v)) := by
    rw [obs28,coeff_upd28 ni,vs_upd28 ni,pos_upd28 ni]
    simp only [fac28,if_true,List.cons_append,List.nil_append,smul_add,smul_smul,
      ← add_assoc,mul_comm (stepSize n) a.val]
    change (2*(1-a.val)*c) * dir v (dir v f) (z+(a.val*h) • v) = _
    ring
  have no (a : Seg) : obs28 (H A B) (i::l) n x D S (upd i false (w,a)) =
      (2*c) * dir d f z := by
    rw [obs28,coeff_upd28 ni,vs_upd28 ni,pos_upd28 ni]
    simp only [fac28,Bool.false_eq_true,if_false,zero_smul,add_zero,
      List.cons_append,List.nil_append]
    rfl
  have ins : zclip n x (insert i S) + h • pos28 l Y w = z + h • v := by
    unfold z
    have e0 : zclip n x (insert i S) = h • v + zclip n x S := by
      rw [zclip,sum_insert ns]
      rfl
    rw [e0]
    abel
  have ins' : obs28 (H A B) l n x D (insert i S) w = c * f (z+h • v) := by
    change c * f (zclip n x (insert i S) + h • pos28 l Y w) = _
    rw [ins]
  have jdx (j : Fin p) : obs28 (H A B) l n x ((i,j)::D) S w =
      c * dir (e i j) f z := by
    change c * dirs (H A B) (vs ++ (e i j)::slotD D) z = _
    rw [insert_dir28 sm _ _ _ _ hz]
  have sumE : (∑ j, x i j * obs28 (H A B) l n x ((i,j)::D) S w) =
      c * ∑ j, x i j * dir (e i j) f z := by
    rw [Finset.mul_sum]
    apply sum_congr rfl; intro j _
    rw [jdx]
    ring
  rw [mean28,ins',sumE]
  simp_rw [yes,no]
  rw [integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  change h^2 * ((2*c * (∫ a : Seg, (1-a.val) * dir v (dir v f) (z+(a.val*h) • v) ∂segμ) +
    2*c * dir d f z)/2) = c*f (z+h • v) - c*f z - h*(c * ∑ j,x i j * dir (e i j) f z)
  change h^2 * (∫ a : Seg, (1-a.val)*dir v (dir v f) (z+(a.val*h) • v) ∂segμ) =
    f (z+h • v) - f z - h*dir v f z at eq
  rw [lin] at eq
  linear_combination c * eq

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.obs_step28
