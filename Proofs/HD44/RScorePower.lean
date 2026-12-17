import HD44.RScoreLinear
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet.Score
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Winner (dot freq likelihood translated_mass)
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)}
variable {l t q η T α M κ K c b B C A H : ℝ}
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {f g : V → ℝ} {x : V} {vs : List V}
variable {θ : V → Directions m} {z : Space m} {S : Set (Vec m)}

theorem jexp (hf : ContDiffAt ℝ ∞ f x) (hz : f x = 0)
    (ap : 1 ≤ A)
    (cost : ∀ us : List V,us.Sublist vs → |jet us f x| ≤ A)
    (lim : vs.length ≤ 6) :
    |jet vs (fun y => exp (f y)) x| ≤ (64*A)^vs.length := by
  suffices ∀ d : ℕ, ∀ us : List V,us.Sublist vs → us.length ≤ d →
      |jet us (fun y => exp (f y)) x| ≤ (64*A)^d from this _ vs (.refl _) le_rfl
  intro d
  have an := zero_le_one.trans ap
  induction d with
  | zero =>
    intro us _ h
    rw [List.eq_nil_of_length_eq_zero (by omega : us.length = 0)]
    simp [jet,hz]
  | succ d ih =>
    intro us hus le
    have pos : 1 ≤ 64*A := by linarith
    cases us with
    | nil => simpa [jet,hz] using (one_le_pow₀ pos (n:=d+1))
    | cons v ws =>
      have near : along v (fun y => exp (f y)) =ᶠ[𝓝 x]
          (fun y => exp (f y)) * along v f := by
        filter_upwards [diff_near hf] with y h
        rw [along,h.hasFDerivAt.exp.fderiv]
        rfl
      have ll := hus.length_le.trans lim
      rw [List.length_cons] at le ll
      rw [jet,jet_near near]
      refine (jproduct (f:=fun y => exp (f y)) (g:=along v f)
        hf.exp (smooth_along hf v) (A:=(64*A)^d * A) ?_).trans ?_
      · intro a b l r
        rw [abs_mul]
        exact mul_le_mul (ih a ((l.cons v).trans hus) (l.length_le.trans (by omega)))
          (cost (v::b) ((r.cons₂ v).trans hus)) (abs_nonneg _) (by positivity)
      · refine (mul_le_mul_of_nonneg_right (show (2:ℝ)^ws.length ≤ 64 from
          (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
            (by omega : ws.length ≤ 6)).trans_eq (by norm_num)) (by positivity)).trans_eq ?_
        rw [pow_succ];ring

theorem jdot {a b : Fin m → V → ℝ}
    (ha : ∀ i, ContDiffAt ℝ ∞ (a i) x) (hb : ∀ i, ContDiffAt ℝ ∞ (b i) x)
    (bd : ∀ us ws : List V,us.Sublist vs → ws.Sublist vs →
      |∑ i,jet us (a i) x * jet ws (b i) x| ≤ A) :
    |∑ i,jet vs (a i*b i) x| ≤ 2^vs.length * A := by
  induction vs generalizing a b with
  | nil => simpa using bd [] [] (.refl _) (.refl _)
  | cons v vs ih =>
    have h i : jet (v::vs) (a i*b i) x = jet vs (along v (a i)*b i) x +
        jet vs (a i*along v (b i)) x := by
      rw [jet,jet_near (Frame.along_prod _ (ha i) (hb i) v)]
      exact jadd ((smooth_along (ha i) _).mul (hb i)) ((ha i).mul (smooth_along (hb i) _)) _
    simp_rw [h,sum_add_distrib]
    refine (abs_add_le _ _).trans ((add_le_add
      (ih (fun i => smooth_along (ha i) v) hb (fun us ws l r => bd (v::us) ws (l.cons₂ v) (r.cons v)))
      (ih ha (fun i => smooth_along (hb i) v) (fun us ws l r => bd us (v::ws) (l.cons v) (r.cons₂ v)))).trans_eq ?_)
    rw [List.length_cons,pow_succ];ring

end HD44.Six.Counts.SparseRank.Tilt.Jet.Score
