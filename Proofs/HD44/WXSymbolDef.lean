import HD44.WXRowDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}


def symbol0 (r : ℂ) (a : Fin n → ℂ) :=
  (∑ i,(r-3)*a i^4/24) + (∑ i,a i^3/6)^2/2

def symbol1 (r : ℂ) (a v : Fin n → ℂ) :=
  (∑ i,(r-1)*a i^2*v i/2) + (∑ i,a i^3/6)*(∑ i,a i*v i)

def symbol2 (r : ℂ) (a v w : Fin n → ℂ) :=
  (∑ i,(r-1)*v i*w i) + (∑ i,a i*v i)*(∑ i,a i*w i)

def symbolD (v : Fin n → ℂ) (f : (Fin n → ℂ) → ℂ) (b : Fin n → ℂ) :=
  fderiv ℂ f b v

theorem fittedCumulant_polar (r : ℂ) (a b : Fin n → ℂ) :
    fittedCumulant r a b = Complex.exp (∑ i,a i^2/2) *
      (1 + symbol0 r a + symbol1 r a b + symbol2 r a b b/2) := by
  have h (i : Fin n) : (r-1)*(a i^2*b i/2+b i^2/2) =
      (r-1)*a i^2*b i/2 + (r-1)*b i*b i/2 := by ring
  simp only [fittedCumulant,symbol0,symbol1,symbol2,h,sum_add_distrib,←sum_div]
  ring

theorem symbol1_zero (r : ℂ) (a : Fin n → ℂ) : symbol1 r a 0 = 0 := by
  simp [symbol1]

theorem symbol2_zero (r : ℂ) (a v : Fin n → ℂ) : symbol2 r a v 0 = 0 := by
  simp [symbol2]

theorem symbol2_symm (r : ℂ) (a v w : Fin n → ℂ) :
    symbol2 r a v w = symbol2 r a w v := by
  unfold symbol2
  rw [mul_comm (∑ i,a i*v i)]
  exact congrArg (fun y => y + _) (sum_congr rfl fun i _ => mul_right_comm _ _ _)

theorem symbol1_line (r : ℂ) (a b v : Fin n → ℂ) (t : ℂ) :
    symbol1 r a (b + t • v) = symbol1 r a b + t * symbol1 r a v := by
  have h (i : Fin n) : (r-1)*a i^2*(b i+t*v i)/2 =
      (r-1)*a i^2*b i/2 + t*((r-1)*a i^2*v i/2) := by ring
  have g (i : Fin n) : a i*(b i+t*v i) = a i*b i + t*(a i*v i) := by ring
  simp only [symbol1,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,g,sum_add_distrib,←mul_sum]
  ring

theorem symbol2_line (r : ℂ) (a w b v : Fin n → ℂ) (t : ℂ) :
    symbol2 r a w (b + t • v) = symbol2 r a w b + t * symbol2 r a w v := by
  have h (i : Fin n) : (r-1)*w i*(b i+t*v i) =
      (r-1)*w i*b i + t*((r-1)*w i*v i) := by ring
  have g (i : Fin n) : a i*(b i+t*v i) = a i*b i + t*(a i*v i) := by ring
  simp only [symbol2,Pi.add_apply,Pi.smul_apply,smul_eq_mul,h,g,sum_add_distrib,←mul_sum]
  ring

theorem symbol2_polar (r : ℂ) (a b v : Fin n → ℂ) (t : ℂ) :
    symbol2 r a (b + t • v) (b + t • v) =
      symbol2 r a b b + 2*t*symbol2 r a v b + t^2*symbol2 r a v v := by
  rw [symbol2_line,symbol2_symm _ _ _ b,symbol2_line,symbol2_symm _ _ (b+t • v) v,
    symbol2_line,symbol2_symm _ _ b v]
  ring

theorem fittedCumulant_line (r : ℂ) (a b v : Fin n → ℂ) (t : ℂ) :
    fittedCumulant r a (b + t • v) = fittedCumulant r a b + t *
      (Complex.exp (∑ i,a i^2/2) * (symbol1 r a v + symbol2 r a v b)) +
      t^2 * (Complex.exp (∑ i,a i^2/2) * symbol2 r a v v / 2) := by
  rw [fittedCumulant_polar,fittedCumulant_polar,symbol1_line,symbol2_polar]
  ring

end HD44.Six.Counts.SparseRank.Tiles
