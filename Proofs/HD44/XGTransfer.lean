import HD44.XGQuot
import HD44.XGSmall
import HD44.XGPoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

open Tiles (GoodMass fullMass mass4 mass33)
open Tiles.StencilMass (all4 all33)
theorem probe_good (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (ne : I.Nonempty) (cen : Tilt.Central n (rowsOf F) q η T t)
    (i l : Vec p) (s w : ℝ) :
    ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (probeWave n P F q t I κ i l (s*h) (w*h)) := by
  obtain ⟨ε,ep,ha⟩ := gaussian_slack n kp law ne
  obtain ⟨A,ba⟩ := ha 1
  have small (u : I → Bool) := (probe_small P kp cen I u i l s w).exponential ep
  filter_upwards [eventually_all.mpr small] with h hh
  refine ⟨fun u => (probeWave_cont ..).measurable,A,?_⟩
  intro u x v
  rw [probeWave_exp n law.std fac]
  exact ba u (fun x v => Complex.exp (probeArg n P F q t I κ i l (s*h) (w*h) u (x,v)))
    (fun x v => hh u (x,v)) x v

theorem transfer4 (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (ne : I.Nonempty) (cen : Tilt.Central n (rowsOf F) q η T t)
    (i : Vec p) :
    (fun k => fullMass I (fun _ => cut n (rowsOf F) q t) (quot4 n P F q t I κ i (mesh k))) =ᶠ[atTop]
      fun k => delta4 (fun s => probe n q t (rowsOf F) i 0 s 0 I) (mesh k) := by
  have good (s : ℝ) :
      ∀ᶠ h in 𝓝[≠] (0:ℝ), GoodMass n (probeWave n P F q t I κ i i (s*h) 0) := by
    simpa only [zero_mul] using probe_good kp law fac ne cen i i s 0
  filter_upwards [all4 (P:=fun s => GoodMass n (probeWave n P F q t I κ i i s 0))
    good] with k hk
  simp_rw [probe_full n kp law fac cen.gate.qp.le]
  simp only [show ∀ s : ℝ, Pop.probeWave n P F q t I κ i 0 s 0 = Pop.probeWave n P F q t I κ i i s 0 by
    intro s; funext u x v; simp [Pop.probeWave,probeShift]]
  exact mass4 n (fun s => probeWave n P F q t I κ i i s 0) _ (mesh k) hk

theorem transfer33 (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (ne : I.Nonempty) (cen : Tilt.Central n (rowsOf F) q η T t)
    (i l : Vec p) :
    (fun k => fullMass I (fun _ => cut n (rowsOf F) q t) (quot33 n P F q t I κ i l (mesh k))) =ᶠ[atTop]
      fun k => delta33 (fun s w =>
        probe n q t (rowsOf F) i l s w I) (mesh k) := by
  filter_upwards [all33 (P:=fun s w => GoodMass n (probeWave n P F q t I κ i l s w))
    (probe_good kp law fac ne cen i l)] with k hk
  simp_rw [probe_full n kp law fac cen.gate.qp.le]
  exact mass33 n (probeWave n P F q t I κ i l) _ (mesh k) hk


end HD44.Six.Counts.SparseRank.Pop
