import HD44.XFPot
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

theorem point_budget (P : RowLaw p) (X : Rows n p) (θ : Vec p)
    (_mn : 0 ≤ m)
    (mass : ∑ i,‖w i‖ ≤ δ*m) :
    ∃ S Y : ℝ, 0 ≤ S ∧ ‖polyPart P w X‖ ≤ δ*m*(1+S)^3 ∧
      m/4*S ≤ Y ∧ 2*sumScore n θ X ≤ Y ∧ exp Y ≤ pot P m θ X := by
  have h : (univ : Finset (Slot p)).Nonempty := ⟨.cov 0 0,mem_univ _⟩
  obtain ⟨j,hj,e⟩ := exists_max_image univ (fun j => |centered P X j|) h
  let S := |centered P X j|
  have sn : 0 ≤ S := abs_nonneg _
  refine ⟨S,max (m/4*S) (2*sumScore n θ X),sn,?_,le_max_left ..,le_max_right ..,?_⟩
  · refine (norm_sum_le ..).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (by positivity))
    rw [sum_mul]
    apply sum_le_sum
    intro g _
    rw [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have b (i : Fin (arity g)) :
        ‖(centered P X (slot g i):ℂ)‖ ≤ 1+S := by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact (e _ (mem_univ _)).trans (le_add_of_nonneg_left zero_le_one)
    refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => b i)).trans ?_
    rw [prod_const,card_univ,Fintype.card_fin]
    exact pow_le_pow_right₀ (le_add_of_nonneg_right sn) (arity_le g)
  · have pn (i : Slot p) (_ : i ∈ univ) : 0 ≤ pairPot P m i X := by
      unfold pairPot; positivity
    have y : exp (m/4*S) ≤ pairPot P m j X := by
      unfold pairPot S
      rcases le_total 0 (centered P X j) with w|w
      · rw [abs_of_nonneg w]
        exact le_add_of_nonneg_right (exp_nonneg _)
      · rw [abs_of_nonpos w,mul_neg,←neg_mul]
        exact le_add_of_nonneg_left (exp_nonneg _)
    unfold pot
    rcases le_total (m/4*S) (2*sumScore n θ X) with r|r
    · rw [max_eq_right r]; exact le_add_of_nonneg_right (sum_nonneg pn)
    · rw [max_eq_left r]
      exact (y.trans (single_le_sum pn hj)).trans (le_add_of_nonneg_left (exp_nonneg _))

theorem compare_point (P : RowLaw p) (X : Rows n p) (θ d : Vec p)
    (up : 3 ≤ U) (en : 0 ≤ E) (mp : 1 ≤ m)
    (dn : 0 ≤ δ) (ds : δ * (scale U^3 * 6) ≤ 1)
    (dr : δ * (1+4*radius E)^3 ≤ exp (-(E+2)))
    (mass : ∑ i,‖w i‖ ≤ δ*m) {l : ℕ} (nl : m ≤ l) (cl : (l:ℝ) ≤ (U+2)*m)
    (xr : X ∈ D → (polyPart P w X).re ≤ m) :
    ‖D.indicator (fun X => rawWave P n θ d X * Complex.exp (polyPart P w X)) X -
      rawWave P n θ d X * MarkLF.expPartial l (polyPart P w X)‖ ≤
      exp (-E*m)*pot P m θ X + Dᶜ.indicator (fun _ => exp (radius E*m)) X := by
  obtain ⟨S,Y,sn,h,yl,yt,b⟩ := point_budget P X θ (zero_le_one.trans mp) mass
  have bound := scalar_cost up en mp sn dn ds dr h yl yt nl cl (X ∈ D) xr
  have eq : ‖rawWave P n θ d X‖ = exp (sumScore n θ X) := by
    simp [rawWave,Uniform.Cubic.pair,Complex.norm_exp,sum_pop]
  have g := bound.trans (add_le_add (mul_le_mul_of_nonneg_left b (exp_nonneg _)) le_rfl)
  by_cases hx : X ∈ D
  · rw [Set.indicator_of_mem hx,Set.indicator_of_not_mem (show X ∉ Dᶜ from fun e => e hx),
      ←mul_sub,norm_mul,eq]
    simpa only [if_pos hx] using g
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_mem (show X ∈ Dᶜ from hx),
      zero_sub,norm_neg,norm_mul,eq]
    simpa only [if_neg hx,zero_sub,norm_neg] using g

end Annulus
end HD44.Six.Counts.SparseRank.Pop
