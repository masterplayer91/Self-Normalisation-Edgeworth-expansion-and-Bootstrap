import HD44.WZExpTail
open Real MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Envelope
variable {E ι : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {ε C : ℝ}


theorem tame4 (F : ℝ → E → ℂ) (hf : ∀ s : ℝ, Small r (fun h y => F (s*h) y)) :
    Tame r (fun h y => stencil4 (fun s => Complex.exp (F s y)) h) := by
  have a := fun (s : ℝ) => (hf s).div_exp 4
  refine (((((a 2).add (a (-2))).add (((a 1).add (a (-1))).scale (-4))).add
    ((a 0).scale 6)).scale (1/24)).congr ?_
  intro h y
  simp only [stencil4,one_mul,neg_mul,zero_mul,div_eq_mul_inv,mul_inv]
  ring

theorem tame22 (F : ℝ → E → ℂ) (hf : ∀ s : ℝ, Small r (fun h y => F (s*h) y)) :
    Tame r (fun h y => stencil22 (fun s => Complex.exp (F s y)) h) := by
  have a := fun (s : ℝ) => (hf s).div_exp 2
  refine ((((a 2).add ((a 1).scale (-2))).add (a 0)).scale (1/2)).congr ?_
  intro h y
  simp only [stencil22,one_mul,zero_mul,div_eq_mul_inv,mul_inv]
  ring

theorem tame3 (F : ℝ → ℝ → E → ℂ) (m : ℕ)
    (hf : ∀ s : ℝ, Tame r (fun h y => F (s*h) h y / (h:ℂ)^(m+3))) :
    Tame r (fun h y => stencil3 (fun s => F s h y) h / (h:ℂ)^m) := by
  refine ((((hf 2).add ((hf (-2)).scale (-1))).add
    (((hf 1).add ((hf (-1)).scale (-1))).scale (-2))).scale (1/12)).congr ?_
  intro h y
  simp only [stencil3,one_mul,neg_mul,div_eq_mul_inv,pow_add,mul_inv]
  ring

theorem tame33 (F : ℝ → ℝ → E → ℂ)
    (hf : ∀ s t : ℝ, Small r (fun h y => F (s*h) (t*h) y)) :
    Tame r (fun h y => stencil33 (fun s t => Complex.exp (F s t y)) h) := by
  have inner (s : ℝ) := tame3 (r:=r) (fun t h y => Complex.exp (F (s*h) t y)) 3
    (fun t => (hf s t).div_exp 6)
  have outer := tame3 (r:=r) (fun s h y => stencil3 (fun t => Complex.exp (F s t y)) h)
    0 inner
  simpa only [pow_zero,div_one,stencil33] using outer

end Envelope
end HD44.Six.Counts.SparseRank.Tiles
