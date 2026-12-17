import HD44.VCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (popLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C M K A t : ℝ}
variable {P Q : RowLaw p} {s d z a θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}
variable {Y : Correction.Faces n p} {F : Fin p → Cubic p}

open Counts.SparseRank (order)
open Uniform.Cubic (On band len extendI extend_meas inside pay_volume band_len)
variable {c H L G G' : ℝ}

/-- Joint measurability before integrating out the observed sample. -/
theorem point_inside_meas (my : ∀ j, Measurable (Y j)) (a s θ : Vec p) (I : Finset (Fin p)) :
    Measurable (fun z : (I → ℝ) × Rows n p => inside I θ (point Y a s z.2) z.1) := by
  have m (j : Fin p) := Counts.SparseRank.pop_meas (p:=p) (n:=n) j
  have e (j : Fin p) := extend_meas I j
  unfold inside point Uniform.Cubic.pair
  fun_prop

theorem transform_meas (my : ∀ j, Measurable (Y j)) (_md : MeasurableSet D)
    (P : RowLaw p) (a s θ : Vec p) (I : Finset (Fin p)) :
    Measurable (transform P Y a D s θ I) :=
  ((point_inside_meas my a s θ I).stronglyMeasurable.integral_prod_right'
    (ν:=(sample P n).restrict D)).measurable

/-- Write an arbitrary nonzero frequency as a unit vector and its radius. -/
theorem transform_radial (P : RowLaw p) (Y : Correction.Faces n p) (a : Vec p)
    (D : Set (Rows n p)) (s θ : Vec p) (I : Finset (Fin p)) (v : I → ℝ) (vp : 0 < len I v) :
    ∃ z, On z I ∧ ∑ j,z j^2 = 1 ∧
      transform P Y a D s θ I v = ∫ X in D, popWave Y a s θ z (len I v) X ∂sample P n := by
  let z := fun j => extendI I v j / len I v
  refine ⟨z,?_,?_,?_⟩
  · intro j hj
    simp [z,extendI,hj]
  · simp only [z,div_pow,←Finset.sum_div]
    have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
    rw [←h,div_self (by positivity)]
  · unfold transform
    apply integral_congr_ae
    filter_upwards with X
    unfold inside Uniform.Cubic.pair point popWave
    dsimp only
    rw [Finset.mul_sum]
    simp only [z,←mul_assoc,mul_div_cancel₀ _ vp.ne']

/-- The common inversion band has a smaller outer radius than the
observed chart estimate, since its exponent of √k is 198 instead of 7. -/
theorem transform_band (up : UpperBand P n Y a D c H L G') (cp : 0 < c)
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ j, |s j| = 1) (ht : On θ I) (til : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    {v : I → ℝ} (vb : v ∈ band n I c H) :
    ‖transform P Y a D s θ I v‖ ≤ exp (-G'*((I.card:ℝ)*Dsize n p)) := by
  have lp := (band_len ine cp vb).1
  obtain ⟨z,hz,un,eq⟩ := transform_radial P Y a D s θ I v lp
  rw [eq]
  apply (up.2 I ine io).2 s θ z ss ht hz un til
  · rw [abs_of_pos lp]
    exact vb.1
  · rw [abs_of_pos lp]
    have ku : 1 ≤ (I.card:ℝ) := by exact_mod_cast ine.card_pos
    have pow : (√(I.card:ℝ))^7 ≤ (√(I.card:ℝ))^198 :=
      pow_le_pow_right₀ (one_le_sqrt.mpr ku) (by decide)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pow lp.le)
      (by positivity)).trans vb.2

/-- Weighted integral of the observed transform. The admissible decay
pays explicitly for the weight and the volume of the frequency band. -/
theorem pop_band_integral (up : UpperBand P n Y a D c H L G') (cp : 0 < c) (hn : 0 ≤ H)
    (gp : A+G+(2*H+2) ≤ G') (my : ∀ j, Measurable (Y j))
    (ine : I.Nonempty) (io : I.card ≤ order n p)
    (ss : ∀ j, |s j| = 1) (ht : On θ I) (til : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (f : (I → ℝ) → ℂ) (mf : Measurable f)
    (fee : ∀ v ∈ band n I c H, ‖f v‖ ≤ exp (A*((I.card:ℝ)*Dsize n p))) :
    IntegrableOn (fun v => f v * transform P Y a D s θ I v) (band n I c H) ∧
    ‖∫ v in band n I c H, f v * transform P Y a D s θ I v‖ ≤
      exp (-G*((I.card:ℝ)*Dsize n p)) := by
  refine pay_volume ine cp hn (mf.mul (transform_meas my up.1 P a s θ I)) ?_
  intro v vb
  rw [norm_mul]
  refine (mul_le_mul (fee v vb) (transform_band up cp ine io ss ht til vb)
    (norm_nonneg _) (exp_pos _).le).trans ?_
  rw [←exp_add,exp_le_exp,←add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith)
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans size_lb))


end HD44.Six.Osc.Retain
