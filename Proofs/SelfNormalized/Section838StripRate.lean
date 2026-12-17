import SelfNormalized.Section838StripBudget
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 700000
variable [NeZero n] [NeZero p]

def densityScale (p : ℕ) := 1+√(2*log p)

theorem densityScale_bound (dd : logSize n p ≤ D) : densityScale p ≤ 3*√D := by
  have dl := (logSize_ge_one n p).trans dd
  have ep : 0 ≤ log n := log_nonneg (by exact_mod_cast (NeZero.one_le : 1 ≤ n))
  have h : log p ≤ D := le_trans (by unfold logSize;linarith) dd
  have s1 : 1 ≤ √D := by simpa using sqrt_le_sqrt dl
  have s2 : √(2*log p) ≤ 2*√D := by
    refine (sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    rw [mul_pow,sq_sqrt (zero_le_one.trans dl)]
    linarith
  unfold densityScale
  linarith

/-- The two half prices from the ordinary and tilted expectations are on
the same scale. Here Λ bounds the enlargement of the logarithm, and b
bounds the *normalized* coefficient of the additional calibration width. -/
def rateConstant (M τ A B K L C H Λ b : ℝ) :=
  2*(3*|padCost M τ A B K L| * Λ^3 + b*|1+C*colConst (2*H) A M|)+1

theorem band_cost {Λ : ℝ} (dd : logSize n p ≤ D) (up : D ≤ Λ*logSize n p)
    (cn : 0 ≤ c) (cb : densityScale p*c ≤ b) :
    densityScale p*(2*budget n p M τ A B K L D C H c)+(rate n p)^2 ≤
    rateConstant M τ A B K L C H Λ b * (logSize n p ^3/n) := by
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have dn := dp.trans_le dd
  have qn : 0 ≤ densityScale p := by unfold densityScale; positivity
  have s := sqrt_pos.mpr dn
  let Z := padCost M τ A B K L
  let X := 1+C*colConst (2*H) A M
  let q := densityScale p
  let T := logSize n p^3/n
  have zp : q*(Z*(D^3/n)/√D) ≤ 3*|Z| * Λ^3*T := by
    have h1 := div_le_div_of_nonneg_right (pow_le_pow_left₀ dn.le up 3) (Nat.cast_nonneg n)
    calc
      _ ≤ q*(|Z| * (D^3/n)/√D) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) s.le) qn
      _ ≤ (3*√D)*(|Z| * (D^3/n)/√D) :=
        mul_le_mul_of_nonneg_right (densityScale_bound dd) (by positivity)
      _ = 3*|Z| * (D^3/n) := by rw [mul_assoc (3:ℝ), mul_div_cancel₀ _ s.ne',←mul_assoc]
      _ ≤ 3*|Z| * ((Λ*logSize n p)^3/n) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by unfold T; ring
  have xp : q*(c*(X*T)) ≤ b*|X| * T := by
    rw [←mul_assoc q c, ←mul_assoc (q*c)]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg qn cn)).trans
      (mul_le_mul_of_nonneg_right cb (abs_nonneg _))) (by unfold T; positivity)
  rw [rate_squared]
  unfold rateConstant budget
  change q*(2*(Z*(D^3/n)/√D + c*(X*T)))+T ≤ (2*(3*|Z| * Λ^3+b*|X|)+1)*T
  rw [mul_left_comm q 2, mul_add q, add_mul _ (1:ℝ), one_mul, mul_assoc (2:ℝ) _ T, add_mul (3*|Z| * Λ^3)]
  exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add zp xp) (by norm_num)) le_rfl

#print axioms band_cost
open Set

/-- Theorem 4.1, original product split at lines 14224--14241. -/
theorem iid_halves_preserving {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α) (k m:ℕ):
    MeasurePreserving (halves (α:=α) k m) (Base.sample Q (k+m)) ((Base.sample Q k).prod (Base.sample Q m)):=by
  let f:=(@finSumFinEquiv k m).symm
  let e:=MeasurableEquiv.piCongrLeft (fun _:Fin k⊕Fin m=>α) f
  let g:=MeasurableEquiv.sumPiEquivProdPi (fun _:Fin k⊕Fin m=>α)
  have eq(x:Fin (k+m)→α):g (e x)=halves k m x:=by
    ext i
    · change e x (Sum.inl i)=_
      have s:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin k⊕Fin m=>α) f x (Fin.castAdd m i)
      simpa [f,e,halves] using s
    · change e x (Sum.inr i)=_
      have s:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _:Fin k⊕Fin m=>α) f x (Fin.natAdd k i)
      simpa [f,e,halves] using s
  have first:=measurePreserving_piCongrLeft (fun _:Fin k⊕Fin m=>(Q:Measure α)) f
  have next:=measurePreserving_sumPiEquivProdPi (fun _:Fin k⊕Fin m=>(Q:Measure α))
  have h:=next.comp first
  change MeasurePreserving (fun x=>g (e x)) _ _ at h
  simpa only [show (fun x=>g (e x))=halves k m from funext eq] using h


theorem thick {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {w : α → ℝ} {z : β → ℝ} {q : ℝ} (qn : 0 ≤ q)
    (wn : ∀ x,0 ≤ w x) (zn : ∀ y,0 ≤ z y)
    (wi : Integrable w μ) (zi : Integrable z ν)
    (wb : (∫x,w x ∂μ) ≤ b) (zb : (∫y,z y ∂ν) ≤ b) :
    (μ.prod ν).real {v | 1 ≤ q*(w v.1 + z v.2)} ≤ q * (2*b) := by
  let W := fun v : α × β => q*(w v.1 + z v.2)
  have wi' : Integrable (fun v : α × β => w v.1) (μ.prod ν) := by
    simpa only [mul_one] using wi.mul_prod (integrable_const (μ:=ν) (1:ℝ))
  have zi' : Integrable (fun v : α × β => z v.2) (μ.prod ν) := by
    simpa only [one_mul] using (integrable_const (μ:=μ) (1:ℝ)).mul_prod zi
  have we : (∫ v : α × β,w v.1 ∂μ.prod ν) = ∫ x,w x ∂μ := by
    simpa only [mul_one,integral_const,measureReal_univ_eq_one,one_smul]
      using integral_prod_mul (μ:=μ) (ν:=ν) w (fun _=>(1:ℝ))
  have ze : (∫ v : α × β,z v.2 ∂μ.prod ν) = ∫ y,z y ∂ν := by
    simpa only [one_mul,integral_const,measureReal_univ_eq_one,one_smul]
      using integral_prod_mul (μ:=μ) (ν:=ν) (fun _=>(1:ℝ)) z
  have g := mul_meas_ge_le_integral_of_nonneg (f:=W)
    (Filter.Eventually.of_forall fun v => mul_nonneg qn (add_nonneg (wn v.1) (zn v.2)))
    ((wi'.add zi').const_mul q) 1
  unfold W at g
  rw [one_mul,integral_const_mul,integral_add wi' zi',we,ze] at g
  exact g.trans (mul_le_mul_of_nonneg_left (by linarith only [wb,zb]) qn)

#print axioms thick
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
