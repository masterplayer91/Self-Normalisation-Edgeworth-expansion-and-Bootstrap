import HD44.WXContractDef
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

theorem active_column_fee (hb : FaceBounds n (TrialPoly.chart Y q t) I W B)
    (bn : 0 ≤ B) (j : Fin p) :
    (∑ i, |activeCoef I (coefficients n (TrialPoly.chart Y q t)) j i| *
      MarkLF.labelFee Y (faceLabels i)) ≤ B * colSum Y W I := by
  have cmp : (∑ r, columnCost Y r * Tilt.Jet.influence W I r) ≤ colSum Y W I := by
    rw [charged_columns,colSum,price_id]
    exact add_le_add (le_add_of_nonneg_left goal_pos.le) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cmp bn)
  simp_rw [MarkLF.fee_eq,mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro r _
  have b := mul_le_mul_of_nonneg_left (activeCoef_incidence hb bn r j) (cc_nn Y r)
  rw [mul_sum] at b
  simpa only [mul_left_comm (columnCost Y r)] using b

theorem contract_direction (ne : I.Nonempty) (v : I → ℝ) :
    ∃ d, On d I ∧ ∑ j,d j^2 = 1 ∧
    ∀ (a : Fin p → TrialPoly.Term p → ℝ) (θ : Vec p),
      MarkLF.faceCoef n a θ d (len I v) = MarkLF.faceCoef n a θ (extendI I v) 1 := by
  have h : (len I v)^2 = ∑ j,extendI I v j^2 := Real.sq_sqrt (by positivity)
  rcases (show 0 ≤ len I v from sqrt_nonneg _).eq_or_lt with hz | hp
  · obtain ⟨i,hi⟩ := ne
    let d : Vec p := fun j => if j = i then 1 else 0
    have zv : ∀ j, extendI I v j = 0 := by
      intro j
      have b : (extendI I v j)^2 ≤ ∑ u,extendI I v u^2 :=
        single_le_sum (fun u _ => sq_nonneg _) (mem_univ j)
      rw [←h,←hz] at b
      nlinarith
    refine ⟨d,?_,?_,?_⟩
    · intro j hj
      simp [d,show j ≠ i from fun e => hj (e.symm ▸ hi)]
    · simp [d,ite_pow]
    · intro a θ
      funext j
      simp [MarkLF.faceCoef,contract,zv,←hz]
  · let d := fun j => extendI I v j / len I v
    refine ⟨d,?_,?_,fun a θ => radial_coef n I v a θ⟩
    · intro j hj
      simp [d,extendI,hj]
    · simp only [d,div_pow,←Finset.sum_div]
      rw [←h,div_self (by positivity)]

theorem contract_mass (ne : I.Nonempty) (ln : 0 ≤ L) (hn : 0 ≤ H) (bn : 0 ≤ B)
    (hb : FaceBounds n (TrialPoly.chart Y q t) I W B)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (hv : v ∈ innerBall n I H) :
    let z := MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ (extendI I v) 1
    (∑ i, ‖z i‖) ≤ B*(L+1+H)*I.card ∧
    (∑ i, ‖z i‖ * MarkLF.labelFee Y (faceLabels i)) ≤ B*(L+1+H)*I.card * colSum Y W I := by
  let a := coefficients n (TrialPoly.chart Y q t)
  obtain ⟨d,hd,unit,h⟩ := contract_direction (n:=n) ne v
  have yb : len I v ≤ H*√(I.card:ℝ)*√(Dsize n p) := hv
  have yp : 0 ≤ len I v := sqrt_nonneg _
  have eq := (activeCoef_faceCoef a ht hd n (len I v)).trans (h a θ)
  dsimp only
  rw [←eq]
  refine ⟨MarkLF.face_mass _ bn hn ln ht tp hd unit yp yb (activeCoef_mass hb bn),?_⟩
  exact (MarkLF.face_incidence _ (mul_nonneg bn (colSum_nn Y W I)) hn ln ht tp hd unit yp yb
    (fun i => MarkLF.labelFee Y (faceLabels i)) (fun _ => MarkLF.fee_nn _ _)
    (active_column_fee hb bn)).trans_eq (by ring)

end HD44.Six.Counts.SparseRank.Tiles
