import SelfNormalized.Section835Transfer
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open ProbabilityTheory
open WildCountSupport.Specification (correl)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation gaussianWeight violations)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {c z : ℝ}
theorem gaussian_gap (st : t ≤ s) :
    normalTail t ≤ normalTail s + (√(2*π))⁻¹ * exp (-(max t 0)^2/2)*(s-t) := by
  let a := (√(2*π))⁻¹ * exp (-(max t 0)^2/2)
  let f := WildCountSupport.ScalarEdgeworth.density
  have v (u : ℝ) (h : u ∈ Set.Ioc t s) : f u ≤ a := by
    unfold f a
    rw [WildCountSupport.ScalarEdgeworth.density_closed]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    rcases le_total t 0 with h0|h0
    · rw [max_eq_right h0]; nlinarith only [sq_nonneg u]
    rw [max_eq_left h0]
    linarith only [pow_le_pow_left₀ h0 h.1.le 2]
  have cost := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    ((integrableOn_const (μ:=(volume:Measure ℝ)) (s:=Set.Ioc t s) (C:=a)).mpr
      (Or.inr (by rw [Real.volume_Ioc];exact ENNReal.ofReal_lt_top)))
    measurableSet_Ioc v
  have ev : (gaussianReal 0 1).real (Set.Ioc t s) ≤ a*(s-t) := by
    rw [Measure.real,gaussianReal_apply_eq_integral _ (by norm_num : (1:NNReal) ≠ 0),
       ENNReal.toReal_ofReal (integral_nonneg fun y=>gaussianPDFReal_nonneg 0 1 y)]
    refine cost.trans_eq ?_
    rw [setIntegral_const,Real.volume_real_Ioc_of_le st,smul_eq_mul,mul_comm]
  have sub : Set.Ioi t ⊆ Set.Ioi s ∪ Set.Ioc t s := fun x hx =>
    (lt_or_ge s x).imp_right (fun b => ⟨hx,b⟩)
  exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add le_rfl ev))

def faceBudget (K η c : ℝ) := exp (((2:ℝ)^K-1)*(-log η)) +
  (√(2*π))⁻¹ * gaussL K η c * ((1+gaussianSaddleCap η)*c)

theorem shifted_tails [NeZero p] (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ l,F i l*F j l)=correl P i j)
    (kp : 0 < K) (ep : 0 < η) (eu : η < 1) (cn : 0 ≤ c)
    (lower : η ≤ gaussianMaxCDF F s) (upper : gaussianMaxCDF F s ≤ 1-η)
    (low : s-t ≤ c/√(logSize 1 p)) (ts : t ≤ s) :
    (p:ℝ)*normalTail t ≤ faceBudget K η c := by
  let l := √(logSize 1 p)
  let a := (√(2*π))⁻¹
  have l1 : 1 ≤ l := by simpa [l] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have lp := zero_lt_one.trans_le l1
  have h := central_actual (n:=1) law fac kp ep eu cn lower upper low ts
  have g := gaussian_moving_saddle_cap (n:=1) P F law fac ep eu upper
  have b : 1+max t 0 ≤ (1+gaussianSaddleCap η)*l := by
    change max s 0 ≤ _*l at g
    linarith only [l1,(max_le_max ts (le_refl (0:ℝ))).trans g]
  have q : (1+max t 0)*(s-t) ≤ (1+gaussianSaddleCap η)*c := by
    have m : 0 ≤ (1+gaussianSaddleCap η)*l := by unfold gaussianSaddleCap;positivity
    exact (mul_le_mul b low (sub_nonneg.mpr ts) m).trans_eq (by change _*l*(c/l) = _;field_simp;ring)
  have an : 0 ≤ a := by unfold a;positivity
  have d := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.mass an) (sub_nonneg.mpr ts)
  have x := mul_le_mul_of_nonneg_left q (mul_nonneg an h.coeff)
  have z := mul_le_mul_of_nonneg_left (gaussian_gap ts) (Nat.cast_nonneg (α:=ℝ) p)
  unfold faceBudget
  unfold a at d x
  linarith only [x,z,d,central_gaussian_tail_budget P F law fac kp ep lower]

#print axioms shifted_tails
end OrdinaryWildThreeHalves.Calibration.Endpoints
