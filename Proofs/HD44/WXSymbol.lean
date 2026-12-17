import HD44.WXSymbolDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}


theorem symbolD_line {f : (Fin n → ℂ) → ℂ} {v b : Fin n → ℂ} {g h : ℂ}
    (df : DifferentiableAt ℂ f b)
    (eq : ∀ t : ℂ,f (b + t • v) = f b + t*g + t^2*h) : symbolD v f b = g := by
  have d : HasDerivAt (fun t : ℂ => b + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add b
  have w : HasDerivAt (fun t : ℂ => f (b + t • v)) (symbolD v f b) 0 := by
    have df' : DifferentiableAt ℂ f (b + (0:ℂ) • v) := by simpa using df
    simpa only [Function.comp_def,symbolD,zero_smul,add_zero] using
      df'.hasFDerivAt.comp_hasDerivAt 0 d
  have e : HasDerivAt (fun t : ℂ => f b + t*g + t^2*h) g 0 := by
    have i := hasDerivAt_id' (0:ℂ)
    simpa using (((i.mul_const g).const_add (f b)).add ((i.pow 2).mul_const h))
  simp_rw [eq] at w
  exact w.unique e

theorem fittedCumulant_zero (r : ℂ) (a : Fin n → ℂ) :
    fittedCumulant r a 0 = Complex.exp (∑ i,a i^2/2) * (1+symbol0 r a) := by
  rw [fittedCumulant_polar,symbol1_zero,symbol2_zero]
  ring

theorem fittedCumulant_D (r : ℂ) (a v b : Fin n → ℂ) :
    symbolD v (fittedCumulant r a) b =
      Complex.exp (∑ i,a i^2/2) * (symbol1 r a v + symbol2 r a v b) := by
  refine symbolD_line ?_ (fittedCumulant_line r a b v)
  unfold fittedCumulant
  fun_prop

theorem fittedCumulant_first (r : ℂ) (a v : Fin n → ℂ) :
    symbolD v (fittedCumulant r a) 0 =
      Complex.exp (∑ i,a i^2/2) * symbol1 r a v := by
  rw [fittedCumulant_D,symbol2_zero,add_zero]

theorem fittedCumulant_DD (r : ℂ) (a v w b : Fin n → ℂ) :
    symbolD w (symbolD v (fittedCumulant r a)) b =
      Complex.exp (∑ i,a i^2/2) * symbol2 r a v w := by
  apply symbolD_line (h:=0)
  · rw [funext (fittedCumulant_D r a v)]
    unfold symbol2
    fun_prop
  · intro t
    rw [fittedCumulant_D,fittedCumulant_D,symbol2_line]
    ring

theorem fittedCumulant_second (r : ℂ) (a v w : Fin n → ℂ) :
    symbolD w (symbolD v (fittedCumulant r a)) 0 =
      Complex.exp (∑ i,a i^2/2) * symbol2 r a v w :=
  fittedCumulant_DD r a v w 0

theorem fittedCumulant_DDD (r : ℂ) (a v w x b : Fin n → ℂ) :
    symbolD x (symbolD w (symbolD v (fittedCumulant r a))) b = 0 := by
  rw [funext (fittedCumulant_DD r a v w)]
  simp [symbolD]

theorem fittedCumulant_third (r : ℂ) (a v w x : Fin n → ℂ) :
    symbolD x (symbolD w (symbolD v (fittedCumulant r a))) 0 = 0 :=
  fittedCumulant_DDD r a v w x 0

end HD44.Six.Counts.SparseRank.Tiles
