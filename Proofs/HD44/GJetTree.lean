import HD44.GJetProjection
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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
namespace Frame
variable (d : Frame ι (E × ℝ)) (z : E × ℝ) {R g : E × ℝ → ℝ}
variable {s : ι} {t : ℝ}

/-- Aggregate of all ordered tangential words at a given depth. -/
def tree (R : E × ℝ → ℝ) : ℕ → Bool → (E × ℝ → ℝ) → ℝ
  | 0, _, g => |g z|
  | k+1, b, g => ∑ i,(tree R k b (tangent R (d.axis i).1 g) +
      d.fee b i * tree R k false (tangent R (d.axis i).1 g))

/-- Constants for the level-set differentiation bound. They depend only on
the depth, reciprocal slope price and aggregate derivatives of the rank. -/
def loss (a c : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => loss a c k * (1 + (3:ℝ)^k * ((3:ℝ)^k * invMajor a c k) * c)

theorem inv_nn (h : 0 ≤ A) (j : 0 ≤ C) (k : ℕ) : 0 ≤ invMajor A C k := by
  induction k with
  | zero => exact h
  | succ k ih => rw [invMajor];positivity

theorem loss_nn (h : 0 ≤ A) (j : 0 ≤ C) (k : ℕ) : 0 ≤ loss A C k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih =>
    have h' := inv_nn h j k
    rw [loss]
    positivity

theorem tree_bound (hr : ContDiffAt ℝ ∞ R z) (nz : vert R z ≠ 0)
    (hs : d.axis s = (0,t)) (ht : t ≠ 0) (hg : ContDiffAt ℝ ∞ g z)
    (ha : |(along (d.axis s) R z)⁻¹| ≤ A)
    (k : ℕ) (b : Bool) (hc : d.cost z k b R ≤ C) :
    d.tree z R k b g ≤ loss A C k * d.cost z k b g := by
  induction k generalizing g b with
  | zero => simp [tree,loss,cost]
  | succ k ih =>
    have hn := (abs_nonneg _).trans ha
    have cn := (d.pos z _ _ _).trans hc
    have h0 := loss_nn hn cn k
    have p0 : 0 ≤ (3:ℝ)^k := by positivity
    have g0 := d.pos z (k+1) b g
    have hq : along (d.axis s) R z ≠ 0 := by rw [d.axis_along z hs]; exact mul_ne_zero ht nz
    have hξ := d.cost_inv z (smooth_along hr (d.axis s)) hq ha k b
      ((d.component z k b R s).trans hc)
    have a0 := mul_nonneg h0 (mul_nonneg
      (mul_nonneg p0 (mul_nonneg p0 (inv_nn hn cn k))) g0)
    have h := d.collect (f:=g) (g:=R) (k:=k) z b
      (fun i e => d.tree z R k e (tangent R (d.axis i).1 g)) h0 a0 (by
        intro i e he
        refine (ih (tangent_smooth hr hg nz _) e
          (((d.smaller z he k _).trans (d.mono z k b _)).trans hc)).trans ?_
        exact (mul_le_mul_of_nonneg_left (d.cost_tangent z hr nz hs ht hg b k hξ i he) h0).trans_eq
          (by ring))
    rw [tree,loss]
    exact (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hc a0))).trans_eq (by ring)

/-- The fee is linear in occurrences; repeated labels are counted with multiplicity. -/
theorem tree_eq (R g : E × ℝ → ℝ) (k : ℕ) (b : Bool) :
    d.tree z R k b g = ∑ u : Fin k → ι, (1 + ∑ j,d.fee b (u j)) *
      |iterate R (List.ofFn fun j => (d.axis (u j)).1) g z| := by
  induction k generalizing g b with
  | zero => simp [tree,iterate]
  | succ k ih =>
    let e := Fin.consEquiv (n:=k) (fun _ => ι)
    rw [tree,←e.sum_comp,Fintype.sum_prod_type]
    apply sum_congr rfl
    intro i _
    rw [ih,ih,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [Fin.sum_univ_succ,List.ofFn_succ]
    cases b <;> simp [e,Fin.consEquiv,iterate,fee]; ring

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
