import SelfNormalized.Section822Row
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def incline (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ) (h:Vec p→ℝ) (t:Vec k) (x:Vec p) :=
  projection J (linear n ε t) (quadPart n s t) x +
    (∑j,t j)/(n:ℝ)*(s/2+√D*h x)
def signedZ (n:ℕ) (ε:ℝ) (a:Fin k→ℂ) (J:Fin k→Fin p) (x:Vec p) := (ε:ℂ)*Z n a J x

theorem incline_meas (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (hm:Measurable h) (t:Vec k) : Measurable (incline n ε J s D h t) := by
  unfold incline projection;fun_prop

theorem phase_eq (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ t:Vec k) (x:Vec p) :
    signedZ n ε (contour θ t) J x - shift n (contour θ t) s D J h x =
       ↑(incline n ε J s D h θ x) + imag (incline n ε J s D h t x) := by
  have sqn:(√(n:ℝ):ℂ)^2=(n:ℂ):=by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast]
  simp only [signedZ,shift,common,contour,waveArgument,Z,Dq,linearWave,quadraticWave,
    incline,imag,projection,linear,quadPart,rawBlockRow,
    Complex.ofReal_sum,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_ofNat,Complex.ofReal_natCast]
  simp only [mul_sum,sum_mul,sum_div,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [div_pow,sqn]
  ring

theorem phase_real (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ t:Vec k) (x:Vec p) :
    (signedZ n ε (contour θ t) J x - shift n (contour θ t) s D J h x).re =
       incline n ε J s D h θ x := by rw [phase_eq,Complex.add_re,Complex.ofReal_re,imag_re,add_zero]

def tilt (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ) (h:Vec p→ℝ) (θ:Vec k) (H T:ℝ) :=
  (guard J h H T).indicator (fun x=>exp (incline n ε J s D h θ x))

theorem tilt_meas (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (hm:Measurable h) (θ:Vec k) (H T:ℝ) : Measurable (tilt n ε J s D h θ H T) :=
  (incline_meas n ε J s D hm θ).exp.indicator (guard_meas J hm H T)

theorem tilt_nn (n:ℕ) (ε:ℝ) (J:Fin k ↪ Fin p) (s D:ℝ)
    (h:Vec p→ℝ) (θ:Vec k) (H T:ℝ) (x:Vec p) : 0 ≤ tilt n ε J s D h θ H T x :=
  Set.indicator_nonneg (fun _ _=>exp_nonneg _) _

end OrdinaryWildThreeHalves.EvenFit.Signed
