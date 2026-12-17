import HD44.GJetInverse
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

lemma split_along (u : E × ℝ) (g : E × ℝ → ℝ) :
    along u g z = horiz g u.1 z + u.2 * vert g z := by
  have e : u = (u.1,0) + u.2 • ((0:E),(1:ℝ)) := by simp
  unfold along
  conv_lhs => rw [e,map_add,map_smul,smul_eq_mul]
  rfl

lemma axis_along (hs : d.axis s = (0,t)) (g : E × ℝ → ℝ) :
    along (d.axis s) g z = t * vert g z := by
  rw [hs,split_along]
  simp [horiz,along,vert]

theorem projection (hr : ContDiffAt ℝ ∞ R z) (nz : vert R z ≠ 0)
    (hs : d.axis s = (0,t)) (ht : t ≠ 0) (i : ι) (g : E × ℝ → ℝ) :
    tangent R (d.axis i).1 g =ᶠ[𝓝 z] (along (d.axis i) g) -
      (along (d.axis i) R * (along (d.axis s) R)⁻¹) * along (d.axis s) g := by
  filter_upwards [(smooth_along hr (0,1)).continuousAt.eventually_ne nz] with y hy
  change vert R y ≠ 0 at hy
  simp only [tangent,Pi.sub_apply,Pi.mul_apply,Pi.inv_apply,d.axis_along y hs,
    split_along y (d.axis i)]
  field_simp
  ring

theorem cost_tangent (hr : ContDiffAt ℝ ∞ R z) (nz : vert R z ≠ 0)
    (hs : d.axis s = (0,t)) (ht : t ≠ 0) (hg : ContDiffAt ℝ ∞ g z)
    (b : Bool) (k : ℕ) (hc : d.cost z k b (along (d.axis s) R)⁻¹ ≤ B)
    (i : ι) {e : Bool} (he : e = b ∨ e = false) :
    d.cost z k e (tangent R (d.axis i).1 g) ≤
      d.cost z k e (along (d.axis i) g) +
      ((3:ℝ)^k * ((3:ℝ)^k * B) * d.cost z (k+1) b g) * d.cost z k e (along (d.axis i) R) := by
  have hq : along (d.axis s) R z ≠ 0 := by rw [d.axis_along z hs]; exact mul_ne_zero ht nz
  have hξ : ContDiffAt ℝ ∞ (along (d.axis s) R)⁻¹ z := (smooth_along hr _).inv hq
  have hm : ContDiffAt ℝ ∞ (along (d.axis i) R * (along (d.axis s) R)⁻¹) z :=
    (smooth_along hr _).mul hξ
  have hs' := smooth_along hg (d.axis s)
  have hprod := d.cost_prod z hm hs' k e
  have hpow : 0 ≤ (3:ℝ)^k := by positivity
  have hx := (d.cost_prod z (smooth_along hr (d.axis i)) hξ k e).trans
    (mul_le_mul_of_nonneg_left ((d.smaller z he _ _).trans hc)
      (mul_nonneg hpow (d.pos z k e _)))
  have hy := (d.component z k e g s).trans (d.smaller z he _ _)
  rw [d.congr z _ _ (d.projection z hr nz hs ht _ _)]
  refine (d.cost_sub z (smooth_along hg _) (hm.mul hs') k e).trans (add_le_add le_rfl ?_)
  refine hprod.trans ?_
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hx hpow) hy (d.pos z k e _)
    (mul_nonneg hpow ((d.pos z k e _).trans hx))).trans_eq (by ring)

end Frame

end HD44.Six.Counts.SparseRank.Tilt.Jet
