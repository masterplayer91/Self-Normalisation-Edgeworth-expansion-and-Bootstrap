import HD44.RBlockBumpGram
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}
variable {x₀ : Arr p}

namespace Block

lemma scale_fact (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (i : Fin p) :
    (fun u => scale Y D x₀ r u i) =
    (fun u => (ratio p r u)⁻¹) * (fun u => (√(normalGram Y D x₀ i i u))⁻¹) := by
  funext u
  have dn : 0 ≤ columnNorm D i := by rw [norm_gram]; positivity
  change r * columnNorm D i / (u.2 * √(localGram Y x₀ u i i)) =
    (r⁻¹ * u.2)⁻¹ * (√(localGram Y x₀ u i i / (columnNorm D i * columnNorm D i)))⁻¹
  rw [Real.sqrt_div' _ (mul_self_nonneg _),Real.sqrt_mul_self dn]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

def scaleCharge (c : ℝ) :=
  mix c (iteratePrice c 1 4) (iteratePrice c (iteratePrice c 68 4) 4)

lemma scale_price (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (cp : 0 < c) (cq : c ≤ q) (qr : q ≤ r)
    (i : Fin p) :
    Priced (axis n p q) (0,r) q (scaleCharge c) (fun u => scale Y D x₀ r u i) := by
  have qp := cp.trans_le cq
  have a := (ratio_price n p qp qr).inv (ratio_one p (qp.trans_le qr)) cp cq
  have b := (normalGram_price eq nl qp r i i).sqrt (normalGram_diag eq sd r i) cp cq
  have d := b.inv (by simp only [normalGram_diag eq sd r i,Real.sqrt_one]) cp cq
  rw [scale_fact]
  exact a.mul d cp cq

def scaledGram (Y D : Rows n p) (x₀ : Arr p) (r : ℝ) (i j : Fin p) :=
  normalGram Y D x₀ i j * ((fun u => scale Y D x₀ r u i) * (fun u => scale Y D x₀ r u j))

def gramCharge (c : ℝ) := mix c 68 (mix c (scaleCharge c) (scaleCharge c))

lemma scaledGram_price (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (cp : 0 < c) (cq : c ≤ q) (qr : q ≤ r)
    (i j : Fin p) :
    Priced (axis n p q) (0,r) q (gramCharge c) (scaledGram Y D x₀ r i j) := by
  have s := scale_price eq sd nl cp cq qr
  exact (normalGram_price eq nl (cp.trans_le cq) r i j).mul ((s i).mul (s j) cp cq) cp cq

end Block

end HD44.Six.Counts.SparseRank.TrialPoly
