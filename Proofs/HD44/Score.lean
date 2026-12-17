import HD44.Danger
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

theorem normalized_sq (x : Rows n p) (j : Fin p) :
    (∑ i,x i j)^2 ≤ (component x j)^2 * (∑ i, x i j ^2) := by
  have q : 0 ≤ ∑ i,x i j ^2 := by positivity
  rcases q.eq_or_lt with h|h
  · have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1:ℝ)) (fun i => x i j)
    simpa only [one_mul,←h,mul_zero] using cs
  · unfold component columnNorm
    rw [div_pow,Real.sq_sqrt h.le,div_mul_cancel₀ _ h.ne']

theorem from_sq {x : Rows n p} {j : Fin p} (hp : 0 ≤ a)
    (h : (∑ i,x i j)^2 ≤ a*(∑ i,x i j^2)) :
    component x j ^2 ≤ a := by
  have q : 0 ≤ ∑ i,x i j ^2 := by positivity
  unfold component columnNorm
  rw [div_pow,Real.sq_sqrt q]
  rcases q.eq_or_lt with e|e
  · rwa [←e,div_zero]
  exact (div_le_iff₀ e).mpr h

theorem exact_drop {x y : Rows n p} {j : Fin p} (m : Fin n → ℝ)
    (bits : ∀ i, m i = 0 ∨ m i = 1) (keep : ∀ i, y i j = (1-m i)*x i j) :
    component x j ^2 ≤ component y j ^2 + ∑ i,m i := by
  let z := fun i => m i * x i j
  have id (i) : y i j + z i = x i j := by rw [keep];unfold z;ring
  have id2 (i) : y i j ^2 + z i ^2 = x i j^2 := by
    rw [keep];unfold z; rcases bits i with e|e <;> simp [e]
  have q (i) : m i ^2 = m i := by rcases bits i with e|e <;> simp [e]
  have zm (i) : m i*z i = z i := by unfold z;rw [←mul_assoc,←sq,q]
  have mn : 0 ≤ ∑ i,m i := sum_nonneg fun i _ => (sq_nonneg _).trans_eq (q i)
  have cs := sum_mul_sq_le_sq_mul_sq univ m z
  simp only [q,zm] at cs
  have u := drop_score (by positivity) (by positivity) mn (by positivity) (normalized_sq y j) cs
  rw [←sum_add_distrib,←sum_add_distrib] at u
  simp_rw [id,id2] at u
  exact from_sq (by positivity) u

theorem drop_column (x : Rows n p) (j : Fin p) :
    component x j ^2 ≤ component (trim x) j ^2 + number (cutoff n p) j x := by
  apply exact_drop (fun i => marked (cutoff n p) j (x i)) (fun i => mark_bit j (x i))
  intro i;unfold trim core marked;split <;> simp

theorem drop_weighted (x : Rows n p) (w : Fin n → ℝ) (j : Fin p) :
    component (weighted x w) j ^2 ≤ component (weighted (trim x) w) j ^2 +
      number (cutoff n p) j x := by
  apply exact_drop (fun i => marked (cutoff n p) j (x i)) (fun i => mark_bit j (x i))
  intro i;unfold weighted trim core marked;split <;> simp

def retained (x z : Rows n p) (s : ℝ) (j : Fin p) :=
  j ∈ changed x ∧ s^2 - number (cutoff n p) j x < component z j ^2
theorem score_imp {x y z : Rows n p} {j : Fin p} (sp : 0 ≤ s)
    (bound : component y j ^2 ≤ component z j ^2 + number (cutoff n p) j x)
    (e : activeFail x y z s j) : retained x z s j := by
  refine ⟨e.1,?_⟩
  rcases e.2 with h|h
  · have q := pow_lt_pow_left₀ h sp (by decide : 2 ≠ 0)
    rw [sq_abs] at q; linarith
  have q := pow_lt_pow_left₀ h sp (by decide : 2 ≠ 0)
  rw [sq_abs] at q; linarith [num_nn (b:=cutoff n p) j x]

theorem fit_retain {ν : ProbabilityMeasure ℝ} {x : Rows n p} {J : ℝ}
    (sp : 0 ≤ s)
    (low : (sample ν n).real {w | lowFail (weighted x w) (weighted (trim x) w) s η} ≤ J*goalRate n p)
    (high : ∀ j,(sample ν n).real {w | retained x (weighted (trim x) w) s j} ≤
      J * penalty K j x /p) : fitTails ν x K J s η := by
  exact ⟨low,fun j => (measureReal_mono (fun w hw =>
    score_imp sp (drop_weighted x w j) hw)).trans (high j)⟩

theorem obs_retain {J : ℝ} (sp : 0 ≤ s)
    (low : (sample P n).real {x | lowFail x (trim x) s η} ≤ J*goalRate n p)
    (high : ∀ j,(sample P n).real {x | retained x (trim x) s j} ≤
      J * (∫ x,penalty K j x ∂sample P n)/p) : obsTails P n K J s η := by
  exact ⟨low,fun j => (measureReal_mono (fun x hx =>
    score_imp sp (drop_column x j) hx)).trans (high j)⟩

end HD44.Six
