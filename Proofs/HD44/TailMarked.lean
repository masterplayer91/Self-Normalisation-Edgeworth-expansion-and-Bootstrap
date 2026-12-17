import HD44.TailEvent
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

variable {D σ : ℝ} {X U : Fin n → E → ℝ}
variable (h : ArrayBound Q X U D s C)

def highMark (X U : Fin n → E → ℝ) (s : ℝ) :=
  {x | 0 < total U x ∧ s^2-total U x < ss X x}

include h
theorem split_mark (i : Fin n) :
    (indRows Q).real {x | U i (x i) = 1 ∧ s^2-total U x < ss X x} ≤
      (indRows Q).real (alarm X U D s C 0) * Erow Q U i := by
  have l : Measurable (ss X) := (bd_total h.bx).m.pow_const 2 |>.div
    (bd_total (Y:=power X 2) fun i => (h.bx i).sq).m
  have u : Measurable (fun x : Fin n → E => U i (x i)) := (h.bu i).m.comp (measurable_pi_apply i)
  have me : MeasurableSet {x | U i (x i) = 1 ∧ s^2-total U x < ss X x} :=
    (measurableSet_eq_fun u measurable_const).inter
      (measurableSet_lt (measurable_const.sub (bd_total h.bu).m) l)
  rw [←(refresh_mp Q i).measureReal_preimage me.nullMeasurableSet]
  let G := {z | U i z = 1}
  have e : (Q i:Measure E).real G = Erow Q U i := by
    have eq : U i = G.indicator (fun _ => (1:ℝ)) := by
      ext z
      rcases h.bit i z with eq|⟨eq,_⟩ <;> simp [Set.indicator,G,eq]
    unfold Erow
    rw [eq,integral_indicator (show MeasurableSet G from measurableSet_eq_fun (h.bu i).m measurable_const),
      setIntegral_const,smul_eq_mul,mul_one]
  rw [←e]
  refine (measureReal_mono (show _ ⊆ alarm X U D s C 0 ×ˢ G from ?_)).trans_eq ?_
  · rintro ⟨x,y⟩ ⟨m1,m2⟩
    change U i (setAt i x y i) = 1 at m1
    rw [show setAt i x y i = y by simp [setAt]] at m1
    exact ⟨alarm_reset h i x y m1 m2,m1⟩
  simp only [Measure.real,Measure.prod_prod,ENNReal.toReal_mul]

theorem marked_risk (sp : 0 < s) (jp : 0 ≤ J) (dim : (p:ℝ) ≤ exp D)
    (price : p*(exp (-(s^2)/2)/s) ≤ J) :
    p*(indRows Q).real (highMark X U s) ≤ millsPrice C J * ∑ i,Erow Q U i := by
  have a : (indRows Q).real (highMark X U s) ≤
      (indRows Q).real (alarm X U D s C 0) * ∑ i,Erow Q U i := by
    rw [mul_sum]
    refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le _).trans
      (sum_le_sum (fun i _ => split_mark h i)))
    rintro x ⟨pos,high⟩
    apply Set.mem_iUnion.mpr
    by_contra! no
    have z (i) : U i (x i) ≤ 0 := by
      rcases h.bit i (x i) with e|⟨e,_⟩
      · exact e.le
      exact (no i ⟨e,high⟩).elim
    exact (not_le_of_gt pos) (sum_nonpos (fun i _ => z i))
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg p)).trans
  rw [←mul_assoc]
  have v := risk h sp jp dim price le_rfl
  rw [exp_zero,mul_one] at v
  exact mul_le_mul_of_nonneg_right v (sum_nonneg (fun _ _ => unbiased_mark h _))
end Mill

end HD44.Six
