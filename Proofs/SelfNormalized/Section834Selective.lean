import SelfNormalized.Section834Survival
import SelfNormalized.Section834Deletions
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

def lightRows (r : ℝ) (x : Rows n p) (j : Fin p) :=
  univ.filter fun i => r*(x i j)^4 ≤ 1

def countFee (r : ℝ) (x : Rows n p) (j : Fin p) :=
  ∑ i, min 1 (r*(x i j)^4)

theorem count_light {r : ℝ} (rn : 0 ≤ r) (x : Rows n p) (j : Fin p) :
    (((lightRows r x j)ᶜ.card):ℝ) ≤ countFee r x j := by
  let I := (lightRows r x j)ᶜ
  have hh : ∑ i ∈ I, min 1 (r*(x i j)^4) = ∑ _i ∈ I,(1:ℝ) := by
    apply sum_congr rfl
    intro i hi
    have h : ¬ r*(x i j)^4 ≤ 1 := fun e => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,e⟩)
    exact min_eq_left (lt_of_not_ge h).le
  simp only [sum_const,nsmul_eq_mul,mul_one] at hh
  exact le_trans hh.symm.le (sum_le_sum_of_subset_of_nonneg (subset_univ I)
    (fun _ _ _ => le_min zero_le_one (by positivity)))

def lightRatio (y : Rows n p) (j : Fin p) (I : Finset (Fin n)) (w : Fin n → ℝ) :=
  (∑ i ∈ I, draw y w i j) / lengthOn (fun i => draw y w i j) I

variable {r t C : ℝ}

/-- It suffices to bound a scalar tail on light rows, only in the
regime in which the capped charge is below half the squared threshold.
All shifts and weights are those computed on the original full array. -/
theorem local_tail (x y : Rows n p) (ν : ProbabilityMeasure ℝ) (j : Fin p)
    (rn : 0 ≤ r) (tp : 0 ≤ t) (cn : 0 ≤ C) (kn : 0 ≤ K)
    (large : 1 ≤ C*((1:ℝ)/p)*exp (K*(t^2/2)))
    (small : countFee r x j < t^2/2 →
      let I := lightRows r x j
      let q := √(t^2-(Iᶜ.card:ℝ))
      (sample ν n).real {w | q < lightRatio y j I w} ≤
        C*((1:ℝ)/p)*exp ((t^2-q^2)/2+(K-1/2)*countFee r x j)) :
    (sample ν n).real {w | t < component (draw y w) j} ≤
        C*((1:ℝ)/p)*exp (K*countFee r x j) := by
  by_cases u : countFee r x j < t^2/2
  · let I := lightRows r x j
    let q := √(t^2-(Iᶜ.card:ℝ))
    have h : (Iᶜ.card:ℝ) ≤ countFee r x j := count_light rn x j
    have l : (Iᶜ.card:ℝ) ≤ t^2 := by linarith only [h,u,sq_nonneg t]
    have incl : {w | t < component (draw y w) j} ⊆ {w | q < lightRatio y j I w} :=
      fun w hw => (surviving (fun i => draw y w i j) I t tp l hw).2
    refine ((measureReal_mono incl).trans (small u)).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
    have qq : q^2 = t^2-(Iᶜ.card:ℝ) := sq_sqrt (sub_nonneg.mpr l)
    change (t^2-q^2)/2 + (K-1/2)*countFee r x j ≤ K*countFee r x j
    linarith only [qq,h]
  · have h := measureReal_mono (μ:=sample ν n)
      (Set.subset_univ {w | t < component (draw y w) j})
    rw [measureReal_univ_eq_one] at h
    exact (h.trans large).trans (mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (not_lt.mp u) kn)) (by positivity))


/-- Uniform cost over the discarded coordinates from the one-column
estimate for light rows. A column is charged to its original capped
fourth-power sum even in the second fit. -/
theorem discarded_light {J : Finset (Fin p)} {δ R : ℝ} {ω : Fin p → ℝ}
    (x y : Rows n p) (ν : ProbabilityMeasure ℝ) (kp : 0 < K)
    (rn : 0 ≤ r) (tp : 0 ≤ t) (rp : 0 ≤ R) (cn : 0 ≤ C)
    (dp : 0 < δ) (du : δ ≤ 1) (ow : ∀ j, (1:ℝ)/p ≤ ω j)
    (fail : ∀ j ∈ Jᶜ, δ ≤ r*∑ i, (x i j)^4)
    (large : 1 ≤ C*((1:ℝ)/p)*exp (K*(t^2/2)))
    (small : ∀ j ∈ Jᶜ, countFee r x j < t^2/2 →
      let I := lightRows r x j
      let q := √(t^2-(Iᶜ.card:ℝ))
      (sample ν n).real {w | q < lightRatio y j I w} ≤
        C*((1:ℝ)/p)*exp ((t^2-q^2)/2+(K-1/2)*countFee r x j)) :
    (sample ν n).real {w | ∃ j ∈ Jᶜ, t < component (draw y w) j} ≤
      (C*(1+1/(K*δ)))*bill R K r ω x := by
  have h := discarded_sum x y ν t kp rn rp cn dp du ow fail
    (fun j hj => local_tail x y ν j rn tp cn kp.le large (small j hj))
  have inc : {w | ∃ j ∈ Jᶜ, t < component (draw y w) j} ⊆
      ⋃ j ∈ Jᶜ, {w | t < component (draw y w) j} := by
    rintro w ⟨j,hj,yj⟩
    exact Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr ⟨hj,yj⟩⟩
  exact (measureReal_mono inc).trans ((measureReal_biUnion_finset_le ..).trans h)
#print axioms local_tail
#print axioms discarded_light
end OrdinaryWildThreeHalves.Calibration.Endpoints
