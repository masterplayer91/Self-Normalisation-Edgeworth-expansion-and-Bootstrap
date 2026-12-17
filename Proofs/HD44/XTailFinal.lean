import HD44.XTailBlock
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}

open Tiles (symbolMass fullMass)
variable {Z₀ : ℝ}

open scoped Osc.Cubic.Observed


/-- All growth constants are chosen before the sample size and the dimension.
The mixed cut term uses the ε² probe estimate twice, producing ε⁴. -/
theorem observed_mass_of_paired (mn : 0 ≤ M) (ep : 0 < η)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (pc : UniformPaired M κ K b ρ) : ObservedMassBounds η M κ K b ρ := by
  let T := locationCost η K
  obtain ⟨B,blo,τb,tbp,chart⟩ := chart_bounds ep mn kp ku b ρ
  obtain ⟨C,clo,τc,tcp,move⟩ := chart_cut_bounds ep mn kp ku b ρ
  have bo : 1 ≤ B := by linarith only [blo,mn]
  have co : 1 ≤ C := by linarith only [clo,mn]
  have bpos := zero_lt_one.trans_le bo
  have cpos := zero_lt_one.trans_le co
  obtain ⟨Z₀,_,τ₀,t₀p,unit⟩ := pc B 3 1 bo le_rfl le_rfl
  obtain ⟨E,decay⟩ := popWave_decay (M:=M) (K:=K) (b:=b) (ρ:=ρ) kp Z₀
  intro A ap
  filter_upwards [Tiles.symbol_truncation E T κ, eventually_ge_atTop (1:ℝ)] with H tr hp
  let L := spatialScale κ H
  have ln : 0 ≤ L := by unfold L spatialScale; positivity
  have en : 0 ≤ absPrice L (ballLoss H T κ) := by
    have bn := Tiles.ballLoss_nn H T κ
    unfold absPrice; positivity
  obtain ⟨c,cp,W₀,_,G₀,_,tf⟩ := observed_waves mn bp ru ap
    (show 1 ≤ 2*B by linarith only [bo]) ln en (show (3:ℝ) ≤ 3 from le_rfl) κ K
  let G := max (frequencyBill H T κ) G₀
  obtain ⟨W,hw,wt⟩ := ((eventually_ge_atTop W₀).and tr).exists
  obtain ⟨Z,_,τz,tzp,pair⟩ := pc B 3 (max H W) bo le_rfl (hp.trans (le_max_left ..))
  refine ⟨c,L,G,cp,le_rfl,le_max_left ..,?_⟩
  intro J jp R rn
  obtain ⟨τf,tfp,wv⟩ := tf R rn
  obtain ⟨τs,tsp,sc⟩ := Tiles.trial_scale T jp
  have pp : 0 < Counts.price K T (exp 4) := by unfold Counts.price; positivity
  let τ := min τb (min τc (min τ₀ (min τz (min τf (min τs (min
    ((η/4)/Counts.price K T (exp 4)) (min (1/B) (min ((C^2)⁻¹) ((exp (W/c+1) ^ 2)⁻¹)))))))))
  have tp : 0 < τ := by unfold τ; positivity
  apply Filter.Eventually.frequently
  filter_upwards [eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (finalPrice Z L W B C T κ)] with N nl top
  refine ⟨τ,tp,?_⟩
  intro n p hn hp' rate rs P law a ac q loc lo pos F fac f rd I ne io r side
  simp only [τ,lt_min_iff] at rate
  obtain ⟨rb,rc,r₀,rz,rf,rs',rp,rB,rC,rcut⟩ := rate
  obtain ⟨ch,pad,_⟩ := chart n p rb rs P law a ac q loc lo pos F fac
  have dc := move n p rc rs P law a ac q loc lo pos F fac
  have bs : B * goalRate n p ≤ 1 := by
    rw [mul_comm]; exact ((lt_div_iff₀ bpos).mp rB).le
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have sm : Counts.price K T (exp 4) * goalRate n p ≤ η/4 := by
    rw [mul_comm]; exact ((lt_div_iff₀ pp).mp rp).le
  have pa : padded η a := by constructor <;> linarith only [ep,ac.1,ac.2]
  have cen := Tilt.pop_central kp ku ep law fac loc pos rg sm pa
  have cen' := Tilt.pop_central kp ku ep law fac loc pos rg sm pad
  have waves : WaveBounds P n q a f R I L c 3 W₀ (absPrice L (ballLoss H T κ)) := by
    intro s θ v ss ht tv hv
    exact wv n p rf law cp le_rfl (le_max_right ..) rd (chart_jets ch) ne io ss ht tv hv
  have core : CoreBounds P n F q a 3 κ Z H W I := fun u x v hx hv =>
    pair n p rz law fac ch ne io u x v (inner_mono n I (le_max_left ..) hx)
      (inner_mono n I (le_max_right ..) hv)
  have bd := decay law (F:=F) (q:=q) (t:=a) ne (fun u x v hx hv =>
    (unit n p r₀ law fac ch ne io u x v hx hv).2.trans
      (mul_le_of_le_one_right (exp_nonneg _) (eps_sq_le loc.small)))
  obtain ⟨_,_,sl,sq,rq⟩ := sc n p rs' q loc I ne io
  exact block_comparison kp law fac jp loc ne io rn le_rfl rd sq sl
    (Tiles.innerBall_subset_low ne cp rcut) (waves_mono waves hw) core cen cen' co
    (eps_shift_small rC) dc bpos.le bs ch side (rq r side) nl top bd wt

theorem observed_of_paired (mn : 0 ≤ M) (ep : 0 < η)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (pc : UniformPaired M κ K b ρ) : ObservedLowBounds η M κ K b ρ :=
  observed_of_mass kp (observed_mass_of_paired mn ep kp ku bp ru pc)

end HD44.Six.Counts.SparseRank.Pop
