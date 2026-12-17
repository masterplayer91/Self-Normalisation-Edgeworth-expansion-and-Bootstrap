import HD44.Slices
open MeasureTheory ProbabilityTheory Real Finset Filter
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace HD44
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 1800000
variable {m n p k l : ℕ} {a b c s t u v x y z D M K L A B C δ η ρ κ : ℝ}

open Wild45 (setAt setAt_mp)
open OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
variable {P : RowLaw p} {R r : ℝ} {d : Rows n p → ℝ}

structure StripTest (P : RowLaw p) (d : Rows n p → ℝ) (R C : ℝ) : Prop where
  dm : Measurable d
  dc : ∀ x, d x ≤ 1
  base : (sample P n).real (band d R) ≤ C*R
  one : ∀ i y s, R ≤ s →
    (sample P n).real {x|d (setAt i x y) ≤ s} ≤ C*s
  two : ∀ i j, i ≠ j → ∀ y s, R ≤ s →
    (sample P n).real {x|d (update2 i j (x,y)) ≤ s} ≤ C*s

theorem cross_toll (rp : 0 < R) (cn : 0 ≤ C) (strip : StripTest P d R C)
    {f : Vec p → ℝ} (fm : Measurable f) (fn : ∀ x, 0 ≤ f x)
    (fi : Integrable f (P:Measure (Vec p))) (fb : (∫ x, f x ∂(P:Measure (Vec p))) ≤ r)
    (cap : n*r ≤ R) :
    (sample P n).real {x | d x ≤ ∑ i, f (x i)} ≤ 11*C*R := by
  let μ := (P:Measure (Vec p))
  let g := fun y : Vec p × Vec p => f y.1 * f y.2
  have gi : Integrable g (μ.prod μ) := fi.mul_prod fi
  have m (i j : Fin n) : Measurable (fun x : Rows n p => f (x i) * f (x j)) :=
    (fm.comp (measurable_pi_apply i)).mul (fm.comp (measurable_pi_apply j))
  have e (i j : Fin n) (ne : i ≠ j) (x : Rows n p) (y : Vec p × Vec p) :
      f (update2 i j (x,y) i) * f (update2 i j (x,y) j) = g y := by
    simp [update2,setAt,ne,g]
  have lp : 0 ≤ ∫ x, f x ∂μ := integral_nonneg fn
  have rn : 0 ≤ r := lp.trans fb
  refine transfer (W:=fun x i => f (x i)) (r:=fun _ => r) rp cn strip.dm strip.dc
    (fun _ _ => fn _) (fun _ => rn) (by simpa using cap)
    (fun i j ne => sliced (update2_preserves P i j) (m i j) gi (e i j ne))
    strip.base ?_ ?_
  · intro i
    let S := {x : Rows n p | R < d x ∧ d x ≤ 2 * f (x i)}
    have sm : MeasurableSet S := (measurableSet_lt measurable_const strip.dm).inter
      (measurableSet_le strip.dm (measurable_const.mul (fm.comp (measurable_pi_apply i))))
    have t := on_slice (μ:=sample P n) (ν:=(P:Measure (Vec p))) (setAt_mp (P:Measure (Vec p)) i) (measurable_const (a:=(1:ℝ))) (integrable_const (1:ℝ))
      (fun _ _ => rfl) sm (fi.const_mul (2*C)) (by
        intro y
        rw [mul_one]
        by_cases h : R ≤ 2*f y
        · refine le_trans (b:= (sample P n).real {x|d (setAt i x y) ≤ 2*f y}) ?_
            ((strip.one i y _ h).trans_eq (by ring))
          exact measureReal_mono fun x hx => by simpa [setAt] using (show
            d (setAt i x y) ≤ 2*f (setAt i x y i) from hx.2)
        · have he : {x|setAt i x y ∈ S} = ∅ := by
            apply Set.eq_empty_of_forall_not_mem
            rintro x ⟨l,u⟩
            exact h (l.le.trans (by simpa [setAt] using u))
          change (sample P n).real {x|setAt i x y ∈ S} ≤ _
          rw [he,measureReal_empty]
          exact mul_nonneg (by positivity) (fn _))
    rw [integral_indicator sm,setIntegral_const,smul_eq_mul,mul_one,integral_const_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_left fb (by positivity))
  · intro i j ne s hs
    have sm : MeasurableSet (band d s) := measurableSet_le strip.dm measurable_const
    have sn := rp.le.trans hs
    have h := on_slice (update2_preserves P i j) (m i j) gi (e i j ne) sm
      (gi.const_mul (C*s)) (fun y => mul_le_mul_of_nonneg_right
        (strip.two i j ne y s hs) (mul_nonneg (fn _) (fn _)))
    unfold g at h
    rw [integral_const_mul,integral_prod_mul] at h
    rw [mul_assoc (C*s) r r]
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul fb fb lp rn) (by positivity))

end HD44
