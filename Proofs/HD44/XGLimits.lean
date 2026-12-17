import HD44.XGTransfer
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

open Tiles (fullMass stencil4 stencil33)
theorem fourth_mass (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (i : Vec p) :
    fullMass I (fun _ => cut n (rowsOf F) q t) (wave4 n P F q t I κ i) =
      fourth n q t (rowsOf F) i I := by
  rw [cen.fourth_eq,truncateAt,if_pos io]
  refine tendsto_nhds_unique ?_ (cen.fourth_tendsto i io)
  apply Tendsto.congr' (transfer4 kp law fac ne cen i)
  refine quot_limit n kp law ne (quot4 n P F q t I κ i) (wave4 n P F q t I κ i)
    (fun u h y => stencil4 (fun s => Complex.exp (probeArg n P F q t I κ i i s 0 u y)) h)
    (probeScalar4 n P F q t I κ i) (quot4_cont n P F q t I κ i) ?_
    (wave4_scalar n P F q t I κ i) ?_ (point4 P cen I κ i) (fun _ => cut n (rowsOf F) q t)
  · intro h u x v
    simp only [quot4,probeWave_exp n law.std fac,probeArg,Tiles.st4_mul]
  · intro u
    apply Tiles.Envelope.tame4 (fun s y => probeArg n P F q t I κ i i s 0 u y)
    intro s
    simpa only [zero_mul] using probe_small P kp cen I u i i s 0

theorem paired_mass (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ne : I.Nonempty)
    (io : I.card ≤ order n p) (i l : Vec p) :
    fullMass I (fun _ => cut n (rowsOf F) q t) (wave33 n P F q t I κ i l) =
      pairedThird n q t (rowsOf F) i l I := by
  rw [cen.paired_eq,truncateAt,if_pos io]
  refine tendsto_nhds_unique ?_ (cen.paired_tendsto i l io)
  apply Tendsto.congr' (transfer33 kp law fac ne cen i l)
  refine quot_limit n kp law ne (quot33 n P F q t I κ i l) (wave33 n P F q t I κ i l)
    (fun u h y => stencil33 (fun s w => Complex.exp (probeArg n P F q t I κ i l s w u y)) h)
    (probeScalar33 n P F q t I κ i l) (quot33_cont n P F q t I κ i l) ?_
    (wave33_scalar n P F q t I κ i l) (fun u =>
      Tiles.Envelope.tame33 (fun s w y => probeArg n P F q t I κ i l s w u y)
        (probe_small P kp cen I u i l)) (point33 P cen I κ i l) (fun _ => cut n (rowsOf F) q t)
  intro h u x v
  simp only [quot33,probeWave_exp n law.std fac,probeArg,Tiles.st33_mul]

end HD44.Six.Counts.SparseRank.Pop
