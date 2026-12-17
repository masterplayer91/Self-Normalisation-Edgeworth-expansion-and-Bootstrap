import HD44.TrialPolyDual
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

def output (Y : Rows n p) (q t : ℝ) (j : Fin p) (x₀ : Arr p) (z : Spec p) :=
  z.2 * √(scatterAt Y z.1 j j) / √(n:ℝ) - chart Y q t j x₀

theorem subtract_constant {g : (ι → ℝ) → ℝ} (hg : ContDiffAt ℝ ∞ g z)
    (a : ℝ) (hk : 1 ≤ k) (u : Fin k → ι) :
    entryD (fun x => g x - a) z k u = entryD g z k u := by
  cases k with
  | zero => omega
  | succ k =>
    rw [entryD,entryD,iterated_jet (hg.sub contDiffAt_const),iterated_jet hg,
      List.ofFn_succ,jet,jet]
    apply jet_near
    filter_upwards [diff_near hg] with y hy
    simp only [along,hy.hasFDerivAt.sub_const a |>.fderiv]

def budgetAt (Y : Rows n p) (q t η T : ℝ) (j : Fin p) (x₀ : Arr p)
    (k : ℕ) (J : Coord p → ℝ) (nn : ∀ i,0 ≤ J i) :=
  let d := frame q J nn
  let y := (x₀,level Y q t x₀)
  Frame.loss (Winner.inverseCost η T) (d.cost y k true (rawRank Y)) k *
    d.cost y k true (output Y q t j x₀)

theorem budget_bound (eq : scatterAt Y x₀ = gram D) (ctrl : Tilt.Central n D q η T t)
    (j : Fin p) (hk : 1 ≤ k) (J : Coord p → ℝ) (nn : ∀ i,0 ≤ J i) :
    (∑ u : Fin k → Coord p,toll J u * |entryD (chart Y q t j) x₀ k u|) ≤
      budgetAt Y q t η T j x₀ k J nn := by
  let y := (x₀,level Y q t x₀)
  let d := frame q J nn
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
  have b := tree_price nn hr hg (level_smooth eq ctrl) hp.ne' (graph_level eq ctrl) q k
  refine le_trans ?_ (b.trans (Frame.tree_bound d y hr hp.ne'
    (s:=none) (t:=q⁻¹) rfl (inv_ne_zero qp.ne') hg inv k true le_rfl))
  apply sum_le_sum
  intro u _
  have a : entryD (restrictGraph (level Y q t) (output Y q t j x₀)) x₀ k u =
      entryD (chart Y q t j) x₀ k u :=
    subtract_constant (chart_smooth eq ctrl j) (chart Y q t j x₀) hk u
  rw [a]

end HD44.Six.Counts.SparseRank.TrialPoly
