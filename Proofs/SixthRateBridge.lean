import SixthMomentBudget
import Mathlib.Data.Nat.Choose.Bounds
open Set MeasureTheory Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation
variable {E Ω : Type*} [MeasurableSpace E] [AddCommMonoid E] [MeasurableAdd₂ E] [MeasurableSpace Ω]

/-- Nonasymptotic sixth-moment rate for the exact fourth-order row jet. The
smooth continuation and its four signed differences are explicit inputs;
nothing about the empirical coverage error is assumed. -/
theorem fourth_jet_endpoint (P G:Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure G]
    (μ : Measure Ω) (W : Ω → ℝ) (wp:∀x,0≤W x)
    (integrable:∀ k:ℕ,k≤6→Integrable (fun x=>W x^k) μ)
    (n : ℕ) (hn : 4≤n) (A:Set E) (ma:MeasurableSet A) (x:E)
    {D H:ℝ} (dp:0≤D) (hp:0≤H)
    (cont:∀m,m+4≤n→∃ S:Test E,
      (∀ y, |(mixed P G (n-4) m (indicatorTest A ma)).value y - S.value y| ≤ D/(n:ℝ)^6) ∧
      |((defect P G)^[4] S).value x| ≤ H*(∫w,W w^3 ∂μ)^4/(n:ℝ)^6):
    |(Measure.pi (fun _:Fin n=>P)).real {y|x+∑i,y i∈A} -
      ∑j ∈ range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect P G)^[j] (indicatorTest A ma))).value x|
      ≤ (16*D+H*(∫w,W w^2 ∂μ)^3*(∫w,W w^6 ∂μ))/(n:ℝ)^2 := by
  let M (k:ℕ):=∫w,W w^k ∂μ
  have M0 (k:ℕ):0≤M k:=integral_nonneg (fun w=>pow_nonneg (wp w) _)
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have s:=replacement_from_continuations P G A ma n 4 hn x (D/(n:ℝ)^6) (H*(M 3)^4/(n:ℝ)^6)
    (by positivity) (by positivity) cont
  have c:(n.choose 4:ℝ)≤(n:ℝ)^4:=by exact_mod_cast Nat.choose_le_pow n 4
  have i:(M 3)^4 ≤ (M 2)^3*M 6 :=four_cubic_moments μ W wp integrable
  have b:=mul_le_mul_of_nonneg_left i hp
  calc _ ≤ _ := s
       _ ≤ (n:ℝ)^4*(2^4*(D/(n:ℝ)^6)+H*(M 3)^4/(n:ℝ)^6) :=
          mul_le_mul_of_nonneg_right c (by positivity)
       _ = (16*D+H*(M 3)^4)/(n:ℝ)^2 := by field_simp;ring
       _ ≤ _ := div_le_div_of_nonneg_right (by dsimp only [M] at b ⊢;linarith only [b]) (sq_nonneg _)

end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.fourth_jet_endpoint
