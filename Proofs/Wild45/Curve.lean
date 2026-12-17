import Wild45.NormalTaylor
import Wild45.Coefficients
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

/- Exact reduction of the degree-six normal Taylor polynomial on the
self-normalization curve. The algebra uses w - 1/2 + x² w² / 2 = 0. -/
set_option maxHeartbeats 12000000
def wcurve (x : ℝ) := 1/(1+√(1+x^2))
theorem wc (x : ℝ) : wcurve x - 1/2 + x^2 * wcurve x^2 / 2 = 0 := by
  unfold wcurve
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1+x^2 by positivity)]
theorem wh (x : ℝ) : √(1+x^2) = 1+x^2*wcurve x := by
  unfold wcurve
  field_simp
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 1+x^2 by positivity)]
theorem wc_cont : Continuous wcurve := by
  unfold wcurve;fun_prop (disch:=intro; positivity)

def A5 (t : ℝ) := -(2*t^4+8*t^2+1)*pdf t/40

def residualPoly (t x w : ℝ) := -t^11*w^6*x^6/720 + t^10*w^5*x^5/120 + t^9*w^6*x^6/72 + t^9*w^5*x^4/120 - t^9*w^4*x^4/48 - t^8*w^5*x^5/12 - t^8*w^4*x^3/24 + t^8*w^3*x^3/36 - t^7*w^6*x^6/48 - t^7*w^5*x^4/20 + 5*t^7*w^4*x^4/24 - t^7*w^4*x^2/24 + t^7*w^3*x^2/12 - t^7*w^2*x^2/48 + t^6*w^5*x^5/8 + t^6*w^4*x^3/4 - 5*t^6*w^3*x^3/18 + t^6*w^3*x/6 - t^6*w^2*x/12 + t^6*w*x/120 + t^5*w^5*x^4/40 - 5*t^5*w^4*x^4/16 + t^5*w^4*x^2/24 - 5*t^5*w^3*x^2/12 + 11*t^5*w^2*x^2/48 - t^4*w^4*x^3/8 + 5*t^4*w^3*x^3/12 - t^4*w^3*x/4 + 13*t^4*w^2*x/24 - t^4*w*x/12 - t^3*w^4*x^2/24 - t^3*w^3*x^2/12 - 17*t^3*w^2*x^2/48 + t^2*w*x/8 - t*w^4*x^2/8 - t*w^3*x^2/4 - 3*t*w^2*x^2/16

def stepSize (t x : ℝ) := -1+x*t*wcurve x

def remΦ (t x : ℝ) := rem0 t x / x^6

theorem remΦ_cont : Continuous (fun p : ℝ × ℝ => remΦ p.1 p.2) := by
  apply continuous_iff_continuousAt.mpr
  rintro ⟨t,x⟩
  by_cases x0 : x=0
  · subst x
    have e : remΦ t 0 = 0 := by simp [remΦ]
    change Tendsto _ _ (𝓝 (remΦ t 0))
    rw [e]
    exact pea0 t
  · have c := pdf_cont
    have d := phi_cont
    unfold remΦ rem0 D0 D1 D2 D3 D4 D5 D6
    fun_prop (disch:=simp [x0])

def curveR (t x : ℝ) := pdf t * residualPoly t x (wcurve x) +
    stepSize t x ^ 6 * remΦ t (x*stepSize t x)

theorem curveR_cont : Continuous (fun p : ℝ × ℝ => curveR p.1 p.2) := by
  have s : Continuous (fun p : ℝ × ℝ => stepSize p.1 p.2) := by
    have := wc_cont
    unfold stepSize; fun_prop
  have r := remΦ_cont.comp
    (continuous_fst.prodMk (continuous_snd.mul s))
  have c := pdf_cont
  have w := wc_cont
  exact Continuous.add (by unfold residualPoly;fun_prop) ((s.pow 6).mul r)

theorem curveR_zero (t : ℝ) : curveR t 0 = 0 := by
  simp [curveR,remΦ,residualPoly]

theorem curve_algebra (t x w p : ℝ) (e : w - 1/2 + x^2*w^2/2 = 0) :
    let h := x*(-1+x*t*w)
    p*h - t*p*h^2/2 + (t^2-1)*p*h^3/6 + (-t^3+3*t)*p*h^4/24 +
    (t^4-6*t^2+3)*p*h^5/120 + (-t^5+10*t^3-15*t)*p*h^6/720 =
      -p*x + (2*t^2+1)*p/6*x^3 + t*(t^2-3)*p/12*x^4 -
      (2*t^4+8*t^2+1)*p/40*x^5 - t*(2*t^4-5*t^2-15)*p/90*x^6 +
      x^6*p*residualPoly t x w := by
  dsimp only [residualPoly]
  linear_combination p*(t^5*w^2*x^6/6 - t^5*w*x^6/6 - t^5*x^6/24 - t^4*w*x^5/2 - t^4*x^5/12 + t^3*w^2*x^6/12 + 2*t^3*w*x^6/3 - t^3*w*x^4/2 + t^3*x^6/12 + t^3*x^4/4 - t^2*x^5/2 + t^2*x^3 + t*w^2*x^6/4 + t*w*x^6/2 - t*w*x^4/2 + 3*t*x^6/8 - 3*t*x^4/4 + t*x^2) * e

theorem curve (t x : ℝ) :
    Φ (t*√(1+x^2)-x) = Φ t - pdf t*x + A3 t*x^3 + A4 t*x^4 +
      A5 t*x^5 + (L6 t/2 + curveR t x)*x^6 := by
  let h := x*stepSize t x
  have ht : t*√(1+x^2)-x = t+h := by unfold h stepSize;rw [wh];ring
  have er : rem0 t h = h^6 * remΦ t h := by
    by_cases he : h = 0
    · simp [he,rem0]
    · exact (mul_div_cancel₀ _ (pow_ne_zero 6 he)).symm
  have eq := curve_algebra t x (wcurve x) (pdf t) (wc x)
  change pdf t*h - t*pdf t*h^2/2 + (t^2-1)*pdf t*h^3/6 +
    (-t^3+3*t)*pdf t*h^4/24 + (t^4-6*t^2+3)*pdf t*h^5/120 +
    (-t^5+10*t^3-15*t)*pdf t*h^6/720 = _ at eq
  rw [ht]
  unfold rem0 D0 D1 D2 D3 D4 D5 D6 at er
  unfold A3 A4 A5 L6 curveR
  change _ = _ - _ + _ + _ + _ + (_ + (_ + _ * remΦ t h))*_
  have ec : h^6 = x^6 * stepSize t x ^ 6 := mul_pow _ _ _
  rw [ec] at er eq
  linear_combination er + eq

end Wild45
