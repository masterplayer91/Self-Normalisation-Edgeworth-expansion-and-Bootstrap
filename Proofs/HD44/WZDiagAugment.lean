import HD44.WZDiagScalar
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

open Winner (freq)

theorem augmented_split (E : Set (ℝ × Vec n)) (me : MeasurableSet E) :
    (∫ y : ℝ, (freq n).real {z : Vec n | (y,z) ∈ E} ∂gaussianReal 0 1) =
      (freq (n+1)).real (Tilt.split ⁻¹' E) := by
  have hi : Integrable (E.indicator (1:ℝ × Vec n → ℝ))
      ((gaussianReal 0 1).prod (freq n)) := (integrable_const _).indicator me
  rw [(Tilt.split_law n).measureReal_preimage me.nullMeasurableSet,←integral_indicator_one me,
    integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with y
  have m : MeasurableSet {z : Vec n | (y,z) ∈ E} :=
    me.preimage (measurable_const.prodMk measurable_id)
  rw [←integral_indicator_one m]
  rfl

/-- In a product Gaussian integral, adding a fresh scalar in one
coordinate increases exactly that coordinate's variance. -/
theorem augmented_event (i : Fin n) {h : ℝ} (hn : 0 ≤ h)
    (E : Set (Vec n)) (me : MeasurableSet E) :
    (∫ y : ℝ, (freq n).real {z : Vec n |
      (fun j => z j + if j=i then √h*y else 0) ∈ E} ∂gaussianReal 0 1) =
      (freq n).real {z : Vec n | (fun j => if j=i then √(1+h)*z j else z j) ∈ E} := by
  let F := fun w : ℝ × Vec n => fun j => w.2 j + if j=i then √h*w.1 else 0
  have mf : Measurable F := by
    apply measurable_pi_lambda
    intro j
    by_cases e : j=i <;> simp only [F,e,if_true,if_false] <;> fun_prop
  let a := fun j => if j=i then √(1+h) else 1
  let A : Rows (n+1) n := Fin.cons (α:=fun _ => Vec n)
    (fun j => if j=i then √h else 0) (fun r j => if r=j then 1 else 0)
  let B : Rows n n := fun r j => if r=j then a j else 0
  have g : gram A = gram B := by
    funext j k
    simp only [gram,Fin.sum_univ_succ,A,B,Fin.cons_zero,Fin.cons_succ,ite_mul,zero_mul,
      one_mul,sum_ite_eq',mem_univ,if_true]
    by_cases e : j=k
    · subst k
      by_cases d : j=i
      · subst j
        simp only [a,if_true,←sq,Real.sq_sqrt hn,Real.sq_sqrt (by positivity : 0 ≤ 1+h)]
        ring
      · simp [a,d]
    · by_cases d : j=i
      · subst j
        simp [e,Ne.symm e]
      · simp [d,e]
  have e₁ (z : Vec (n+1)) :
      (fun j => ∑ r, z r * A r j) = F (Tilt.split z) := by
    funext j
    simp only [F,Tilt.split,A,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,mul_ite,
      mul_one,mul_zero,sum_ite_eq',mem_univ,if_true]
    rw [add_comm,mul_comm (z 0)]
  have e₂ (z : Vec n) :
      (fun j => ∑ r, z r * B r j) = (fun j => if j=i then √(1+h)*z j else z j) := by
    funext j
    simp [B,a,mul_ite,mul_comm (z j)]
  refine (augmented_split (F ⁻¹' E) (me.preimage mf)).trans ?_
  have hx := law_gram g E me
  simp only [e₁,e₂] at hx
  exact hx

end HD44.Six.Counts.SparseRank.Tiles
