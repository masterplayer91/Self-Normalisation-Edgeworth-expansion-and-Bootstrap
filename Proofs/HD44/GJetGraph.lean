import HD44.GJetSharp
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
variable {R g f : E × ℝ → ℝ} {u : E → ℝ} {z : E} {β₀ : ℝ}

def restrictGraph (u : E → ℝ) (g : E × ℝ → ℝ) (x : E) := g (x,u x)
def vert (R : E × ℝ → ℝ) := along (0,1) R
def horiz (R : E × ℝ → ℝ) (v : E) := along (v,0) R

/-- Differentiate along the level set R=β₀, entirely in the unreduced
variables. Only the rank slope is divided out. -/
def tangent (R : E × ℝ → ℝ) (v : E) (g : E × ℝ → ℝ) (y : E × ℝ) :=
  horiz g v y - horiz R v y / vert R y * vert g y

def iterate (R : E × ℝ → ℝ) : List E → (E × ℝ → ℝ) → E × ℝ → ℝ
  | [], g => g
  | v::vs,g => iterate R vs (tangent R v g)

theorem tangent_smooth {y : E × ℝ} (hr : ContDiffAt ℝ ∞ R y) (hg : ContDiffAt ℝ ∞ g y)
    (nz : vert R y ≠ 0) (v : E) : ContDiffAt ℝ ∞ (tangent R v g) y :=
  (smooth_along hg (v,0)).sub
    (((smooth_along hr (v,0)).div (smooth_along hr (0,1)) nz).mul
      (smooth_along hg (0,1)))

theorem restrict_along (hg : ContDiffAt ℝ ∞ g (z,u z)) (hu : ContDiffAt ℝ ∞ u z)
    (v : E) :
    ∀ᶠ x in 𝓝 z, along v (restrictGraph u g) x =
      horiz g v (x,u x) + along v u x * vert g (x,u x) := by
  have c : ContinuousAt (fun x => (x,u x)) z := continuousAt_id.prodMk_nhds hu.continuousAt
  filter_upwards [diff_near hu,c.eventually (diff_near hg)] with x du dg
  have d := dg.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk du.hasFDerivAt)
  have e := DFunLike.congr_fun d.fderiv v
  change along v (restrictGraph u g) x = fderiv ℝ g (x,u x) (v,along v u x) at e
  rw [e,show (v,along v u x) = (v,0) + (along v u x) • ((0:E),(1:ℝ)) by simp,
    map_add,map_smul,smul_eq_mul]
  rfl

theorem restrict_tangent (hr : ContDiffAt ℝ ∞ R (z,u z)) (hg : ContDiffAt ℝ ∞ g (z,u z))
    (hu : ContDiffAt ℝ ∞ u z) (nz : vert R (z,u z) ≠ 0)
    (eq : ∀ᶠ x in 𝓝 z, R (x,u x) = β₀) (v : E) :
    along v (restrictGraph u g) =ᶠ[𝓝 z] restrictGraph u (tangent R v g) := by
  have sz : ContDiffAt ℝ ∞ (restrictGraph u (vert R)) z :=
    (smooth_along hr (0,1)).comp (f:=fun x => (x,u x)) z (contDiffAt_id.prodMk hu)
  filter_upwards [restrict_along hg hu v,implicit_first hr hu eq v,
    sz.continuousAt.eventually_ne nz] with x dx imp ne
  change vert R (x,u x) * along v u x + horiz R v (x,u x) = 0 at imp
  have co : along v u x = -(horiz R v (x,u x) / vert R (x,u x)) := by
    rw [←neg_div,eq_div_iff (show vert R (x,u x) ≠ 0 from ne)]
    linarith only [imp]
  change along v (restrictGraph u g) x = tangent R v g (x,u x)
  rw [dx,co,tangent,neg_mul,sub_eq_add_neg]

lemma jet_near {f g : E → ℝ} (eq : f =ᶠ[𝓝 z] g) (vs : List E) : jet vs f z = jet vs g z := by
  induction vs generalizing f g with
  | nil => exact eq.self_of_nhds
  | cons v vs ih =>
    apply ih
    exact eq.fderiv (𝕜:=ℝ) |>.mono fun x hx => DFunLike.congr_fun hx v

theorem graph_jet (hr : ContDiffAt ℝ ∞ R (z,u z)) (hg : ContDiffAt ℝ ∞ g (z,u z))
    (hu : ContDiffAt ℝ ∞ u z) (nz : vert R (z,u z) ≠ 0)
    (eq : ∀ᶠ x in 𝓝 z, R (x,u x) = β₀) (vs : List E) :
    jet vs (restrictGraph u g) z = iterate R vs g (z,u z) := by
  induction vs generalizing g with
  | nil => rfl
  | cons v vs ih =>
    rw [jet,iterate,jet_near (restrict_tangent hr hg hu nz eq v)]
    exact ih (tangent_smooth hr hg nz v)

end HD44.Six.Counts.SparseRank.Tilt.Jet
