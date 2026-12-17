import DilationExact
/-! Even the logarithmic version is little-o at the last retained power.
This is a uniqueness argument only. The sharper estimate must come from the
sampling comparison, independent of this limit. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Dilation
open Specification Experiments MeasureTheory Real Filter Finset
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ : ℝ}

theorem limit_from_log (ss : 1 ≤ s) (dp : 0 < δ) {C w : ℝ}
    (cn : 0 ≤ C) (wn : 0 ≤ w) (f : ℕ → ℝ)
    (est : ∀ᶠ k : ℕ in atTop,
      |f k| ≤ C / (k:ℝ)^(((s:ℝ)-1+δ)/2) * (1+(((s:ℝ)-1+δ)/2)*log k)^w)
    (hn : 0 < n) : Tendsto (stretch s f n) atTop (𝓝 0) := by
  let a := ((s:ℝ)-1+δ)/2
  let b := ((s-1:ℕ):ℝ)/2
  have ab : a = b + δ/2 := by
    dsimp [a,b]
    rw [Nat.cast_sub ss,Nat.cast_one]
    ring
  have bn : 0 ≤ b := by unfold b; positivity
  have an : 0 ≤ a := by rw [ab]; positivity
  let k := fun j : ℕ => n*(j+1)^2
  have kt : Tendsto k atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_add_atTop_nat 1)
    intro j
    exact le_trans (by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos j) :
      j+1 ≤ (j+1)^2) (Nat.le_mul_of_pos_left _ hn)
  have rt := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp kt
  have lt := ((isLittleO_log_rpow_rpow_atTop w (by positivity : 0 < δ/2)).tendsto_div_nhds_zero.comp
    rt).const_mul (C*(1+a)^w)
  rw [mul_zero] at lt
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lt
    (Eventually.of_forall fun j => abs_nonneg _)
  filter_upwards [kt.eventually est,(Real.tendsto_log_atTop.comp rt).eventually (eventually_ge_atTop 1)]
    with j hj hl
  change 1 ≤ log (k j) at hl
  change |f (k j)| ≤ C / (k j:ℝ)^a * (1+a*log (k j))^w at hj
  have kp : 0 < (k j:ℝ) := by unfold k; positivity
  have hp : 0 < ((j+1:ℕ):ℝ) := by positivity
  have scale : ((j+1:ℕ):ℝ)^(s-1) ≤ (k j:ℝ)^b := by
    have h : ((j+1:ℕ):ℝ)^2 ≤ (k j:ℝ) := by
      exact_mod_cast (show (j+1)^2 ≤ k j from Nat.le_mul_of_pos_left _ hn)
    apply le_trans _ (rpow_le_rpow (sq_nonneg _) h bn)
    rw [← rpow_natCast_mul hp.le,show (↑(2:ℕ):ℝ)*b=((s-1:ℕ):ℝ) by dsimp [b]; ring,
      rpow_natCast]
  have ln : 0 ≤ log (k j) := le_trans zero_le_one hl
  have hlog : (1+a*log (k j))^w ≤ (1+a)^w * (log (k j))^w := by
    rw [← mul_rpow (by positivity) ln]
    apply rpow_le_rpow (by positivity) _ wn
    linarith
  change |((j+1:ℕ):ℝ)^(s-1) * f (k j)| ≤ C*(1+a)^w * ((log (k j))^w/(k j:ℝ)^(δ/2))
  rw [abs_mul,abs_of_pos (pow_pos hp _)]
  calc
    _ ≤ (k j:ℝ)^b * (C / (k j:ℝ)^a * ((1+a)^w * (log (k j))^w)) :=
      mul_le_mul scale (hj.trans (mul_le_mul_of_nonneg_left hlog (by positivity))) (abs_nonneg _) (by positivity)
    _ = _ := by
      rw [show (k j:ℝ)^a = (k j:ℝ)^b * (k j:ℝ)^(δ/2) by rw [ab,rpow_add kp]]
      field_simp
      ring

theorem limit_from_rate (ss : 1 ≤ s) (dp : 0 < δ) {C : ℝ} (cn : 0 ≤ C) (f : ℕ → ℝ)
    (est : ∀ᶠ k : ℕ in atTop, |f k| ≤ C / (k:ℝ)^(((s:ℝ)-1+δ)/2))
    (hn : 0 < n) : Tendsto (stretch s f n) atTop (𝓝 0) := by
  apply limit_from_log ss dp cn (le_refl (0:ℝ)) f _ hn
  simpa using est

end SelfNormalized.FixedEndpoint.Dilation
#print axioms SelfNormalized.FixedEndpoint.Dilation.limit_from_log
