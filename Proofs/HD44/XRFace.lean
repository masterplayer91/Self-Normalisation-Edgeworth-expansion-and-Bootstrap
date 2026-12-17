import HD44.XRReplace
import HD44.XTermSize
import HD44.XFWeights
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


variable {F : Mat p} {θ d s : Vec p} {q a : ℝ} {α : Fin p → ℂ} {k : ℕ}

theorem replace_face (co : 1 ≤ C) (ko : 1 ≤ (k:ℝ)) (bo : 1 ≤ B) (eu : eps n p ≤ 1)
    (f : FaceBounds P n F q a θ d s C k)
    (low : LowJets P n α (B*exp ((k:ℝ)/4)*eps n p)) :
    let w := faceCoef P n q a θ d
    let x := contraction (row0 P n α) (term1 P n α) (term2 P n α)
      (fun i => w (.inl ![i])) (fun i j => w (.inr (.inl ![i,j])))
    let z := baseModel P n F q a θ d α
    ‖x - z‖ ≤ exp ((11*B^3+10*C+1)*k)*goalRate n p ∧
    ‖z - 1‖ ≤ exp ((11*B^3+10*C+1)*k)*eps n p^2 := by
  intro w x z
  let T := B * exp ((k:ℝ)/4)
  let R := 11*T^3
  have to1 : 1 ≤ T :=
    one_le_mul_of_one_le_of_one_le bo (one_le_exp (by positivity))
  have rn : 0 ≤ R := by unfold R; positivity
  have ep := eps_pos (n:=n) (p:=p)
  have l : 11*(T*eps n p)^2 ≤ R*eps n p^2 := by
    unfold R
    rw [mul_pow T,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ to1 (by decide : 2 ≤ 3)) (sq_nonneg _)) (by norm_num)
  have v : 2*(T*eps n p)^3 ≤ R*eps n p^3 := by
    unfold R
    rw [mul_pow T,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity)
  obtain ⟨gm,hm⟩ := coeff_mass f.mass
  obtain ⟨hc,hl,hq⟩ := term_size low
  have h := replace_coeff (g:=fun i => w (.inl ![i])) (h:=fun i j => w (.inr (.inl ![i,j])))
    (g₀:=baseOne n F q a θ d) (h₀:=baseTwo n F q a θ d) (c:=row0 P n α)
    (L:=term1 P n α) (Q:=term2 P n α) co ko ep eu rn gm hm f.one f.two f.third1 f.third2
    (hc.trans l) (fun i => (hl i).trans (by split_ifs <;> first | exact l | exact v | exact le_rfl))
    (fun i j => (hq i j).trans (by split_ifs <;> first | exact l | exact v | exact le_rfl))
  have est : R * exp (10*C*k) ≤ exp ((11*B^3+10*C+1)*k) := by
    have bb : 11*B^3 ≤ exp (11*B^3*k) :=
      (le_mul_of_one_le_right (by positivity) ko).trans (le_trans
        (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))
    unfold R T
    rw [mul_pow,←Real.exp_nat_mul,←mul_assoc]
    apply (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right bb (exp_pos _).le) (exp_pos _).le).trans
    rw [←exp_add,←exp_add,exp_le_exp]
    norm_num
    linarith only [ko]
  change ‖x - contraction _ _ _ _ _‖ ≤ _ ∧ ‖contraction _ _ _ _ _ - 1‖ ≤ _ at h
  simp only [Function.comp_def,pure_contraction] at h
  rw [←rate_eq]
  exact ⟨h.1.trans (mul_le_mul_of_nonneg_right est (by positivity)),
    h.2.trans (mul_le_mul_of_nonneg_right est (by positivity))⟩

end HD44.Six.Counts.SparseRank.Pop
