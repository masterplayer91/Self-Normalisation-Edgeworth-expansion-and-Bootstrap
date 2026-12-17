import HD44.TrialPolyFirst
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

/-- A fixed-level bound for positive degrees. The first derivative must
be horizontal. Only its descendants may use the vertical direction. -/
def horizontalBudget (Y : Rows n p) (q t η T : ℝ) (j : Fin p) (x₀ : Arr p) (k : ℕ) :=
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  let y := (x₀,level Y q t x₀)
  firstBudget d y (k-1) (Winner.inverseCost η T) (d.cost y k true (rawRank Y))
    (rawRank Y) (output Y q t j x₀)

theorem horizontal_bound (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (j : Fin p) (hk : 1 ≤ k) :
    (∑ u : Fin k → Coord p,|entryD (chart Y q t j) x₀ k u|) ≤
      horizontalBudget Y q t η T j x₀ k := by
  obtain _|k := k
  · omega
  let y := (x₀,level Y q t x₀)
  let d := frame (ι:=Coord p) q 0 (fun _ => le_rfl)
  have h0 : d.mark = 0 := by funext i;cases i <;> rfl
  have qp := ctrl.gate.qp
  have r : q < level Y q t x₀ := by rw [level_eq eq];exact ctrl.interior
  have hr := raw_smooth eq ctrl (qp.trans r)
  have sl := raw_slope eq ctrl
  have hp : 0 < vert (rawRank Y) y := pos_of_mul_pos_right (qp.trans_le sl)
    (Winner.inv_pos ctrl.gate.ep ctrl.gate.tp).le
  have inv : |(along (d.axis none) (rawRank Y) y)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos qp hp)]
    exact (div_le_iff₀ hp).mpr sl
  have sc : ContDiffAt ℝ ∞ (fun z : Spec p => scatterAt Y z.1 j j) y :=
    ((scatter_smooth Y j j).comp contDiff_fst).contDiffAt
  have hg : ContDiffAt ℝ ∞ (output Y q t j x₀) y :=
    ((contDiffAt_snd.mul (sc.sqrt (diag_pos eq ctrl.gate.safeX j).ne')).div_const _).sub
      contDiffAt_const
  have b := tree_price (J:=0) (fun _ => le_rfl) hr hg (level_smooth eq ctrl)
    hp.ne' (graph_level eq ctrl) q (k+1)
  refine le_trans ?_ (b.trans (horizontal_tree (d:=d) hr hp.ne'
    (t:=q⁻¹) rfl (inv_ne_zero qp.ne') h0 hg inv (k:=k) le_rfl))
  apply sum_le_sum
  intro u _
  have a : entryD (restrictGraph (level Y q t) (output Y q t j x₀)) x₀ (k+1) u =
      entryD (chart Y q t j) x₀ (k+1) u :=
    subtract_constant (chart_smooth eq ctrl j) (chart Y q t j x₀) hk u
  simp [a,toll]

theorem horizontal_coef (ctrl : Tilt.Central n (trim Y) q η T t)
    (bd : ∀ j, ∀ k : ℕ,1 ≤ k → k ≤ 3 →
      √(Dsize n p) * horizontalBudget Y q t η T j 0 k ≤ B) :
    CoefBound n (chart Y q t) B := by
  intro j k hk hu
  have eq : scatterAt Y 0 = gram (trim Y) := by funext i l; simp [scatterAt]
  exact (mul_le_mul_of_nonneg_left (horizontal_bound eq ctrl j hk) (sqrt_nonneg _)).trans
    (bd j k hk hu)

end HD44.Six.Counts.SparseRank.TrialPoly
