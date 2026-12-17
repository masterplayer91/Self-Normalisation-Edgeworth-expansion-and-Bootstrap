import HD44.GJetTree
import HD44.GJetFixed
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}

def axes (q s : ℝ) (L : Fin k → Fin p → Params p) (J : Fin p → ℝ)
    (h : ∀ j,0 ≤ J j) : Frame (Option (Fin k × Fin p)) (Params p × ℝ) where
  axis
    | none => (0,q⁻¹)
    | some (i,j) => (s⁻¹ • L i j,0)
  mark
    | none => 0
    | some (_,j) => J j
  nn a := by cases a with | none => exact le_rfl | some a => exact h a.2

def price (J : Fin p → ℝ) (t : Tuple p k) := 1 + ∑ i,J (t i)

theorem axes_slope (h : Central n D q η T α) (hJ : ∀ j,0 ≤ J j)
    (s : ℝ) (L : Fin k → Fin p → Params p) :
    |(along ((axes q s L J hJ).axis none) (rankFn n D) (0,cut n D q α))⁻¹| ≤
      Winner.inverseCost η T := by
  have a := h.slope_price
  unfold vertical at a
  rw [cutSection_zero] at a
  have hp : 0 < vert (rankFn n D) (0,cut n D q α) := h.positive
  have hq := h.gate.qp
  rw [Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
    abs_of_pos (div_pos hq hp)]
  exact (div_le_iff₀ hp).mpr a

theorem jet_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {u : E} (hf : ContDiffAt ℝ ∞ f u) (r : ℝ) (V : Fin k → E) :
    jet (List.ofFn fun i => r • V i) f u = r^k * jet (List.ofFn V) f u := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    have eq := cons_sum hf (fun _ : Unit => r) (fun _ => V 0)
      (List.ofFn fun i : Fin k => r • V i.succ)
    simp only [Fintype.sum_unique] at eq
    rw [List.ofFn_succ,eq,List.ofFn_succ,jet,jet,ih (smooth_along hf _) (fun i => V i.succ)]
    ring

theorem axes_sum (h : Central n D q η T α) (hJ : ∀ j,0 ≤ J j)
    (s : ℝ) (L : Fin k → Fin p → Params p) {g : Params p × ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g (0,cut n D q α)) :
    (∑ t : Tuple p k, price J t *
      |jet (List.ofFn fun i => L i (t i)) (restrictGraph (cutSection n D q α) g) 0 / s^k|) ≤
      (axes q s L J hJ).tree (0,cut n D q α) (rankFn n D) k true g := by
  let d := axes q s L J hJ
  let e : Tuple p k → (Fin k → Option (Fin k × Fin p)) := fun t i => some (i,t i)
  have he : Function.Injective e := by
    intro a b h
    funext i
    simpa [e] using congrFun h i
  have hg' : ContDiffAt ℝ ∞ g (0,cutSection n D q α 0) := by rw [cutSection_zero];exact hg
  have hu : ContDiffAt ℝ ∞ (restrictGraph (cutSection n D q α) g) 0 :=
    hg'.comp (f:=fun x => (x,cutSection n D q α x)) 0 (contDiffAt_id.prodMk h.section_smooth)
  rw [Frame.tree_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image e)) (fun u _ _ => mul_nonneg (add_nonneg zero_le_one
      (sum_nonneg fun i _ => d.fee_nn true (u i))) (abs_nonneg _)))
  rw [sum_image he.injOn]
  apply sum_le_sum
  intro t _
  change price J t * |_| ≤ price J t *
    |iterate (rankFn n D) (List.ofFn fun i => s⁻¹ • L i (t i)) g (0,cut n D q α)|
  rw [←fixed_jet h hg,jet_scale hu s⁻¹ (fun i => L i (t i)),inv_pow,←div_eq_inv_mul]

theorem axes_bound (h : Central n D q η T α) (hJ : ∀ j,0 ≤ J j)
    (s : ℝ) (L : Fin k → Fin p → Params p) {g : Params p × ℝ → ℝ}
    (hg : ContDiffAt ℝ ∞ g (0,cut n D q α))
    (hc : (axes q s L J hJ).cost (0,cut n D q α) k true (rankFn n D) ≤ C) :
    (∑ t : Tuple p k, price J t *
      |jet (List.ofFn fun i => L i (t i)) (restrictGraph (cutSection n D q α) g) 0 / s^k|) ≤
      Frame.loss (Winner.inverseCost η T) C k *
        (axes q s L J hJ).cost (0,cut n D q α) k true g := by
  have hr := smooth_rank h.reg h.gate.safeX (h.gate.qp.trans h.interior)
  have nz : 0 < vert (rankFn n D) (0,cut n D q α) := h.positive
  exact (axes_sum h hJ s L hg).trans (Frame.tree_bound _ _ hr nz.ne'
    (s:=none) (t:=q⁻¹) rfl (inv_ne_zero h.gate.qp.ne') hg (axes_slope h hJ s L) k true hc)

end HD44.Six.Counts.SparseRank.Tilt.Jet
