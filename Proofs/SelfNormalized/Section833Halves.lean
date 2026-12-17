import SelfNormalized.Section833Jensen
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {k l : ℕ} [NeZero k] [NeZero l]
variable {F : Forms ι α} {L : α → ℝ}
variable {m : (Fin (k+l) → α) → α} {m₁ : (Fin k → α) → α} {m₂ : (Fin l → α) → α}

omit [MeasurableSpace α] in
theorem empirical_append (v : α → ℝ) (x : Fin k → α) (y : Fin l → α) :
    empirical v (Fin.append x y) =
      ((k:ℝ)*empirical v x+(l:ℝ)*empirical v y)/((k:ℝ)+l) := by
  have kp : (k:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne k
  have lp : (l:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne l
  simp only [empirical,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Nat.cast_add,
    mul_div_cancel₀ _ kp,mul_div_cancel₀ _ lp]

omit [MeasurableSpace α] in
theorem empirical_convex (v : α → ℝ) (x : Fin k → α) (y : Fin l → α) :
    empirical v (Fin.append x y)^2 ≤ empirical v x ^ 2+empirical v y ^ 2 := by
  rw [empirical_append,div_pow]
  have kp : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have lp : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos l
  apply (div_le_iff₀ (by positivity : 0 < ((k:ℝ)+l)^2)).mpr
  let a := empirical v x
  let b := empirical v y
  change ((k:ℝ)*a+l*b)^2 ≤ (a^2+b^2)*((k:ℝ)+l)^2
  linarith only [show 0 ≤ (k:ℝ)*l*(a-b)^2 by positivity,
    show 0 ≤ (k:ℝ)*(k+l:ℝ)*b^2 by positivity,
    show 0 ≤ (l:ℝ)*(k+l:ℝ)*a^2 by positivity]

omit [MeasurableSpace α] in
theorem empirical_split (v : α → ℝ) (vn : ∀ z, 0 ≤ v z)
    (x : Fin k → α) (y : Fin l → α) :
    empirical v (Fin.append x y) ≤ empirical v x + empirical v y := by
  have nn {b : ℕ} (z : Fin b → α) : 0 ≤ empirical v z :=
    div_nonneg (sum_nonneg fun i _ => vn _) (by positivity)
  have kp : 0 < (k:ℝ) := by exact_mod_cast NeZero.pos k
  have lp : 0 < (l:ℝ) := by exact_mod_cast NeZero.pos l
  rw [empirical_append,div_le_iff₀ (by positivity : 0 < (k:ℝ)+l)]
  linarith only [mul_nonneg kp.le (nn y),mul_nonneg lp.le (nn x)]

omit [MeasurableSpace α] in
theorem width_split (map : MeanMap F L m) (left : MeanMap F L m₁) (right : MeanMap F L m₂)
    (τ d : ℝ) (x : Fin k → α) (y : Fin l → α) :
    F.meanWidth L τ d m (Fin.append x y) ≤ F.meanWidth L τ d m₁ x + F.meanWidth L τ d m₂ y := by
  let T := 2*(17+9*|τ|)*d^2
  have tn : 0 ≤ T := by unfold T;positivity
  have a : F.meanCost (m (Fin.append x y)) ≤ F.meanCost (m₁ x) + F.meanCost (m₂ y) := by
    unfold Forms.meanCost
    rw [←sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [←mul_add,map.fx,map.fy,map.fz,left.fx,left.fy,left.fz,right.fx,right.fy,right.fz]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    linarith only [empirical_convex (F.x j) x y,empirical_convex (F.y j) x y,
      empirical_convex (F.z j) x y]
  have b : L (m (Fin.append x y)) ^ 2 ≤ L (m₁ x)^2 + L (m₂ y)^2 := by
    rw [map.fl,left.fl,right.fl]
    exact empirical_convex _ _ _
  have c := empirical_split (expandedU F.envelope L)
    (fun z => add_nonneg (F.bounded z).nonneg (show 0≤L z^4 by positivity)) x y
  refine (add_le_add (add_le_add a b) (mul_le_mul_of_nonneg_left c tn)).trans_eq ?_
  unfold Forms.meanWidth T
  ring

#print axioms width_split

end OrdinaryWildThreeHalves.Calibration
