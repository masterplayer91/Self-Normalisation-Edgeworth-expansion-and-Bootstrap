import ShortTaylorLine
import Row28Defs
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix ContDiff
open Set (Icc)
variable {p s r n : ℕ} {K : ℝ}
open Block RowCoefficient
variable {F : E r p → ℝ} {C : ℝ}

theorem norm_v28 (x : Rows r p) (i : Fin r) : ‖v28 x i‖ = size (x i) := by
  simp only [v28,Pi.norm_single,Prod.norm_def,norm_one,size]

theorem norm_d28 (x : Rows r p) (i : Fin r) : ‖d28 x i‖ = ‖x i‖ := by
  simp only [d28,Pi.norm_single,Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]

theorem norm_delta28 (np : 0 < n) (x : Rows r p) (i : Fin r) :
    ‖delta28 n x i‖ ≤ 2 * size (x i) ^ 2 := by
  have sq : 1 ≤ √(n:ℝ) := by
    simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast np)
  obtain ⟨_,bb,hh⟩ := cut_size (x i) sq
  rw [delta28,norm_smul,stepSize,inv_inv,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  change √(n:ℝ) * ‖cutVec (√(n:ℝ)) (x i) - x i‖ ≤ _
  by_cases h : cutVec (√(n:ℝ)) (x i) = x i
  · rw [h,sub_self,norm_zero,mul_zero]; positivity
  have b : ‖cutVec (√(n:ℝ)) (x i) - x i‖ ≤ size (x i) + size (x i) :=
    (norm_sub_le ..).trans (add_le_add ((le_max_right 1 _).trans bb) (le_max_right ..))
  exact (mul_le_mul (hh h) b (norm_nonneg _) (size_pos _).le).trans_eq (by ring)

theorem size_weight28 (x : Rows r p) (i : Fin r) : size (x i) ≤ weight x := by
  have h : 1 ≤ ∏ j ∈ univ.erase i, size (x j) := by
    simpa using prod_le_prod (s:=univ.erase i) (f:=fun _ => (1:ℝ))
      (g:=fun j => size (x j)) (fun _ _ => zero_le_one) (fun _ _ => le_max_left ..)
  unfold weight
  rw [← mul_prod_erase _ _ (mem_univ i)]
  exact le_mul_of_one_le_right (size_pos _).le h

theorem norm_pos28 (l : List (Fin r)) (x : Rows r p) (w : Choices r) :
    ‖pos28 l x w‖ ≤ weight x := by
  apply (pi_norm_le_iff_of_nonneg (weight_pos x).le).mpr
  intro i
  unfold pos28
  split_ifs
  · have ha : ‖lam (w i)‖ ≤ 1 := by
      unfold lam
      split
      · rw [Real.norm_eq_abs,abs_of_nonneg (w i).2.property.1]; exact (w i).2.property.2
      · simp
    rw [norm_smul,Prod.norm_def,norm_one]
    exact (mul_le_of_le_one_left (zero_le_one.trans (le_max_left 1 _)) ha).trans (size_weight28 x i)
  · rw [norm_zero]; exact (weight_pos _).le

theorem coeff28_bound (l : List (Fin r)) (w : Choices r) :
    |coeff28 l w| ≤ 2^l.length := by
  induction l with
  | nil => simp [coeff28]
  | cons i l ih =>
    have a : |fac28 (w i)| ≤ 2 := by
      have al := (w i).2.property.1
      have ar := (w i).2.property.2
      unfold fac28
      split
      · exact abs_le.mpr ⟨by linarith,by linarith⟩
      · norm_num
    change |fac28 (w i) * coeff28 l w| ≤ _
    rw [List.length_cons,pow_succ',abs_mul]
    exact mul_le_mul a ih (abs_nonneg _) (by norm_num)

theorem vs28_length (l : List (Fin r)) (x d : Rows r p) (w : Choices r) :
    (vs28 l x d w).length ≤ 2*l.length := by
  induction l with
  | nil => simp [vs28]
  | cons i l ih =>
    unfold vs28 at *
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

theorem prod_nonneg28 (u : List (E r p)) : 0 ≤ (u.map (fun v => ‖v‖)).prod := by
  induction u with
  | nil => simp
  | cons a u ih => exact mul_nonneg (norm_nonneg _) ih

theorem vs28_prod (l : List (Fin r)) (x y d : Rows r p) (w : Choices r)
    (by' : ∀ i, size (y i) ≤ size (x i)) (bd : ∀ i, ‖d i‖ ≤ 2 * size (x i)^2) :
    ((vs28 l y d w).map (fun v => ‖v‖)).prod ≤ 2^l.length * (l.map fun i => size (x i)).prod ^ 2 := by
  induction l with
  | nil => simp [vs28]
  | cons i l ih =>
    let k := if (w i).1 then [v28 y i,v28 y i] else [d28 d i]
    have a : (k.map (fun v => ‖v‖)).prod ≤ 2 * size (x i)^2 := by
      unfold k
      split
      · simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,norm_v28,← sq]
        exact (pow_le_pow_left₀ (size_pos _).le (by' i) 2).trans
          (le_mul_of_one_le_left (sq_nonneg _) (by norm_num))
      · simpa [norm_d28] using bd i
    have u : 0 ≤ ((vs28 l y d w).map (fun v => ‖v‖)).prod := prod_nonneg28 _
    change ((k ++ vs28 l y d w).map (fun v => ‖v‖)).prod ≤ _
    rw [List.map_append,List.prod_append,List.length_cons,pow_succ,List.map_cons,List.prod_cons]
    exact (mul_le_mul a ih u (by positivity)).trans_eq (by ring)

theorem curve28_generic (sm : ContDiffOn ℝ ∞ F U) (cn : 0 ≤ C)
    (b : ∀ j ≤ 2*r+s, ∀ z ∈ U, ‖iteratedFDeriv ℝ j F z‖ ≤ C)
    (x y d : Rows r p) (w : Choices r)
    (by' : ∀ i, size (y i) ≤ size (x i)) (bd : ∀ i, ‖d i‖ ≤ 2 * size (x i)^2)
    {k : ℕ} (hk : k ≤ s) {t : ℝ} (ht : t • pos28 univ.toList y w ∈ U) :
    |iteratedDeriv k (curve28 F univ.toList y d w) t| ≤
      4^r * C * weight x ^ 2 * weight x ^ k := by
  let l : List (Fin r) := univ.toList
  let v := vs28 l y d w
  let z := pos28 l y w
  let L := List.replicate k z ++ v
  have ll : l.length = r := by simp [l]
  have vl : v.length ≤ 2*r := by simpa only [ll] using vs28_length l y d w
  have ln : L.length ≤ 2*r+s := by
    unfold L
    rw [List.length_append,List.length_replicate]
    omega
  have ac : |coeff28 l w| ≤ 2^r := by simpa only [ll] using coeff28_bound l w
  have av : (v.map (fun v => ‖v‖)).prod ≤ 2^r * weight x ^ 2 := by
    simpa only [l,Finset.length_toList,card_univ,Fintype.card_fin,prod_map_toList,weight]
      using vs28_prod l x y d w by' bd
  have az : ‖z‖ ≤ weight x := (norm_pos28 l y w).trans
    (prod_le_prod (fun i _ => (size_pos _).le) (fun i _ => by' i))
  have ap : (L.map (fun v => ‖v‖)).prod ≤ weight x ^ k * (2^r * weight x ^ 2) := by
    unfold L
    rw [List.map_append,List.prod_append,List.map_replicate,List.prod_replicate]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) az _) av (prod_nonneg28 _) (pow_nonneg (weight_pos _).le _)
  have ap' := (dirs_bound sm L (t • z) ht).trans
    (mul_le_mul (b _ ln _ ht) ap (prod_nonneg28 _) cn)
  unfold curve28
  rw [line_deriv sm _ _ _ ht,abs_mul]
  apply (mul_le_mul ac ap' (abs_nonneg _) (by positivity)).trans_eq
  rw [show (4:ℝ)=2*2 by norm_num,mul_pow]
  ring

theorem curve28_small (sm : ContDiffOn ℝ ∞ F U) (cn : 0 ≤ C)
    (b : ∀ j ≤ 2*r+s, ∀ z ∈ U, ‖iteratedFDeriv ℝ j F z‖ ≤ C)
    (x : Rows r p) (w : Choices r) {k : ℕ} (hk : k ≤ s)
    {t : ℝ} (ht : t • pos28 univ.toList x w ∈ U) :
    |iteratedDeriv k (curve28 F univ.toList x 0 w) t| ≤ 4^r * C * weight x ^ 2 * weight x ^ k :=
  curve28_generic sm cn b x x 0 w (fun i => le_rfl) (fun i => by simp; positivity) hk ht

theorem curve28_large (sm : ContDiffOn ℝ ∞ F U) (cn : 0 ≤ C)
    (b : ∀ j ≤ 2*r+s, ∀ z ∈ U, ‖iteratedFDeriv ℝ j F z‖ ≤ C)
    (x : Rows r p) (w : Choices r) (np : 0<n)
    (ht : stepSize n • pos28 univ.toList (clip n x) w ∈ U) :
    |curve28 F univ.toList (clip n x) (delta28 n x) w (stepSize n)| ≤ 4^r * C * weight x ^ 2 := by
  have sq : 1 ≤ √(n:ℝ) := by simpa using sqrt_le_sqrt (show (1:ℝ) ≤ n by exact_mod_cast np)
  simpa using curve28_generic sm cn b x (clip n x) (delta28 n x) w
    (fun i => (cut_size _ sq).2.1) (norm_delta28 np x) (Nat.zero_le _) ht

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.curve28_small
#print axioms SelfNormalized.FixedEndpoint.Short.curve28_large
