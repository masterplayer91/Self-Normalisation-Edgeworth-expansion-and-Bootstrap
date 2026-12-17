import CurveModel
/-! The density chart for the one-row Gaussian path. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Curve
open Specification Experiments OperatorCylinder MeasureTheory Real Filter Set
open GaussianOrthant (bil)
open scoped BigOperators Topology Matrix
variable {p : ℕ} {κ K : ℝ}

def U (i : Datum p κ K) := window i.x
def weight (i : Datum p κ K) := size i.x
def shift (i : Datum p κ K) (t : ℝ) (j : Fin p) := (t / √(1-t^2)) * i.x j
def scale (i : Datum p κ K) (t : ℝ) (j : Fin p) := √(1 + (shift i t j)^2)
def argument (i : Datum p κ K) (t : ℝ) (y : Vec p) (j : Fin p) :=
  scale i t j * y j - shift i t j
def pre (i : Datum p κ K) (t : ℝ) (_y : Vec p) :=
  (∏ j, scale i t j) * (Z i)⁻¹
def exponent (i : Datum p κ K) (t : ℝ) (y : Vec p) :=
  -(bil i.H (argument i t y) (argument i t y))/2

abbrev Good (f : Kernel (Datum p κ K) p) := Controlled U weight f

theorem scale_gap {i : Datum p κ K} {t : ℝ} (ht : t ∈ U i) :
    1/4 ≤ 1-t^2 := by
  have h : |t| < 3/4 := ht.1
  nlinarith [sq_abs t,abs_nonneg t]

theorem time_good : Good (p:=p) (κ:=κ) (K:=K) (fun _ t _ => t) := by
  have b : ∃ C : ℝ, ∀ i : Datum p κ K, |1 / weight i| ≤ C := by
    refine ⟨1,fun i => ?_⟩
    rw [one_div,abs_inv,abs_of_pos (show 0 < weight i from size_pos i.x)]
    exact inv_le_one_of_one_le₀ (le_max_left ..)
  have a : ∃ C : ℝ, ∀ i : Datum p κ K, ∀ t ∈ U i, |t*1| ≤ C :=
    ⟨3/4,fun _ t ht => by rw [mul_one]; exact ht.1.le⟩
  simpa only [mul_one] using (Controlled.linear (p:=p) (U:=U) (w:=weight)
    (fun _ : Datum p κ K => (1:ℝ)) b a)

theorem shift_good (j : Fin p) : Good (κ:=κ) (K:=K) (fun i t _ => shift i t j) := by
  have small (i : Datum p κ K) : |i.x j| ≤ weight i :=
    (norm_le_pi_norm i.x j).trans (le_max_right 1 _)
  have a : Good (κ:=κ) (K:=K) (fun i t _ => t*i.x j) := by
    apply Controlled.linear
    · refine ⟨1,?_⟩
      intro i
      rw [abs_div,abs_of_pos (show 0 < weight i from size_pos _)]
      exact (div_le_one (size_pos i.x)).mpr (small i)
    · refine ⟨2,?_⟩
      intro i t ht
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (small i) (abs_nonneg t)).trans ht.2.le
  have b : Good (p:=p) (κ:=κ) (K:=K) (fun _ t _ => 1-t^2) :=
    (Controlled.scalar 1).sub time_good.sq
  have c := b.sqrt ⟨1/4,by norm_num,fun _ _ ht _ => scale_gap ht⟩
  have d := c.inv ⟨√(1/4),by positivity,fun _ _ ht _ => sqrt_le_sqrt (scale_gap ht)⟩
  have e : (fun (i : Datum p κ K) t (_ : Vec p) => shift i t j) =
      fun i t _ => t*i.x j*(√(1-t^2))⁻¹ := by
    funext i t y; unfold shift; ring
  rw [e]; exact a.mul d

theorem scale_good (j : Fin p) : Good (κ:=κ) (K:=K) (fun i t _ => scale i t j) := by
  exact ((Controlled.scalar 1).add (shift_good j).sq).sqrt
    ⟨1,zero_lt_one,fun _ _ _ _ => le_add_of_nonneg_right (sq_nonneg _)⟩

theorem argument_good (j : Fin p) : Good (κ:=κ) (K:=K) (fun i t y => argument i t y j) :=
  ((scale_good j).mul (Controlled.spatial j)).sub (shift_good j)

theorem pre_good (kp : 0 < κ) (Kp : 0 < K) : Good (p:=p) (κ:=κ) (K:=K) pre :=
  (Controlled.prod Finset.univ (fun j i t _ => scale i t j) scale_good).mul
    (Controlled.constant (fun i => (Z i)⁻¹) (normalizer_uniform p kp Kp))

theorem exponent_good : Good (p:=p) (κ:=κ) (K:=K) exponent := by
  have b : Good (p:=p) (κ:=κ) (K:=K)
      (fun i t y => bil i.H (argument i t y) (argument i t y)) := by
    unfold bil
    apply Controlled.sum Finset.univ (fun j i t y =>
      ∑ k, argument i t y j * (i.H j k * argument i t y k))
    intro j
    apply Controlled.sum Finset.univ (fun k i t y =>
      argument i t y j * (i.H j k * argument i t y k))
    intro k
    exact (argument_good j).mul ((Controlled.constant (fun i => i.H j k)
      ⟨κ⁻¹, fun i => i.entries j k⟩).mul (argument_good k))
  unfold exponent
  simp only [div_eq_mul_inv]
  exact b.neg.mul (Controlled.scalar _)

theorem shift_bd (i : Datum p κ K) (t : ℝ) (ht : t ∈ U i) (j : Fin p) :
    |shift i t j| ≤ 4 := by
  have zz : (1:ℝ)/2 ≤ √(1-t^2) := by
    apply (le_sqrt (by norm_num) (by linarith [scale_gap ht])).mpr
    linarith [scale_gap ht]
  have small : |i.x j| ≤ size i.x := (norm_le_pi_norm i.x j).trans (le_max_right 1 _)
  have t' := (mul_le_mul_of_nonneg_left small (abs_nonneg t)).trans ht.2.le
  have z : 0 < √(1-t^2) := by linarith
  rw [shift, div_mul_eq_mul_div, abs_div, abs_mul, abs_of_pos z, div_le_iff₀ z]
  linarith

theorem exponent_decay (Kp : 0 < K) : Decays (p:=p) (U (κ:=κ) (K:=K)) exponent := by
  have lp : 0 < K⁻¹ := inv_pos.mpr Kp
  refine ⟨K⁻¹/4, K⁻¹*(8*p), by positivity, ?_⟩
  intro i t ht y
  have each (j : Fin p) : (y j)^2 ≤ 2 * (argument i t y j)^2 + 32 := by
    have e := pow_le_pow_left₀ (abs_nonneg _) (shift_bd i t ht j) 2
    rw [sq_abs] at e
    have h : (y j)^2 ≤ (scale i t j * y j)^2 := by
      rw [mul_pow,scale,sq_sqrt (by positivity)]
      exact le_mul_of_one_le_left (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
    unfold argument
    nlinarith only [h,e,sq_nonneg (scale i t j*y j - 2*shift i t j)]
  have u := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => each j)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] at u
  have v : qsize y ≤ 2 * qsize (argument i t y) + p*32 := u
  unfold exponent
  linarith only [i.lower (argument i t y), mul_le_mul_of_nonneg_left v lp.le]

set_option maxHeartbeats 800000 in
theorem rowCurve_regular (p : ℕ) (kp : 0 < κ) (Kp : 0 < K) :
    Regular U weight (fun i : Datum p κ K => rowCurve i.A i.B i.x) := by
  refine regular_integral (ι:=Datum p κ K) (p:=p) (U:=U) (w:=weight) (f:=pre) (g:=exponent) (fun i => i.B) (fun i => window_open i.x)
    (fun i => size_pos i.x) (pre_good kp Kp) exponent_good (exponent_decay Kp)
    (fun i => rowCurve i.A i.B i.x) ?_
  intro i t _
  let v : Params p := Sum.elim (shift i t) (fun j => (shift i t j)^2)
  change gaussianBoundary i.A i.B v = _
  have hv (j:Fin p) : 0 < 1+v (.inr j) := by
    change 0 < 1+(shift i t j)^2
    positivity
  rw [gaussian_boundary_density i.A i.H i.inv _ i.event v hv]
  unfold testIntegral
  apply setIntegral_congr_fun i.event
  intro y _
  change ((∏ j,scale i t j) * exp (exponent i t y)) / Z i = pre i t y * exp (exponent i t y)
  unfold pre; ring

end SelfNormalized.FixedEndpoint.Curve
#print axioms SelfNormalized.FixedEndpoint.Curve.rowCurve_regular
