import HD44.RInterJet
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Steps Laplace
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false


variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
variable {x : V} {θ : V → Tilt.Directions m} {S : Set (Vec m)}

/-- Interchange of any finite list of directional derivatives with the signed
Gaussian integral, including integrability of the resulting mixed derivative. -/
theorem mass_exchange (ms : MeasurableSet S) (sm : ContDiffAt ℝ ∞ θ x)
    (z : θ x = 0) (vs : List V) :
    Integrable (fun w => mask S w * jet vs
      (fun y => exp (Laplace.lin feature w (coef (θ y)))) x) (law m) ∧
    jet vs (fun y => Tilt.mass S (θ y)) x =
      ∫ w, mask S w * jet vs (fun y => exp (Laplace.lin feature w (coef (θ y)))) x ∂law m := by
  let t := fun y => coef (θ y)
  have hs : ContDiffAt ℝ ∞ t x := (smooth_coef m).contDiffAt.comp x sm
  have ht : t x ∈ domain (Terms m) := by simp [t,z,domain]
  have ne : (fun y => Tilt.mass S (θ y)) =ᶠ[𝓝 x]
      Exchange.weighted (law m) feature (mask S) (fun _ => 1) t := by
    filter_upwards [hs.continuousAt.eventually ((domain_open _).eventually_mem ht)] with y hy
    rw [Exchange.weighted,one_mul]
    exact Tilt.repr ms hy
  have ex := Exchange.exchange (envelope m) (meas_mask ms) (mask_le S) hs ht
    (contDiffAt_const (c:=(1:ℝ))) vs
  rw [jet_near ne]
  unfold Exchange.term Exchange.integrand at ex
  simpa only [t,one_mul] using ex

theorem mass_jet (ms : MeasurableSet S) (sm : ContDiffAt ℝ ∞ θ x)
    (z : θ x = 0) (vs : List V) :
    jet vs (fun y => Tilt.mass S (θ y)) x =
      ∫ w, mask S w * jet vs (fun y => exp (Laplace.lin feature w (coef (θ y)))) x ∂law m :=
  (mass_exchange ms sm z vs).2

theorem mass_jet_integrable (ms : MeasurableSet S) (sm : ContDiffAt ℝ ∞ θ x)
    (z : θ x = 0) (vs : List V) :
    Integrable (fun w => mask S w * jet vs
      (fun y => exp (Laplace.lin feature w (coef (θ y)))) x) (law m) :=
  (mass_exchange ms sm z vs).1

end HD44.Six.Counts.SparseRank.Tilt.Jet
