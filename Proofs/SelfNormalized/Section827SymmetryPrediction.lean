import SelfNormalized.Section827SymmetryProfile
import SelfNormalized.Section826BoxCDF
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

variable {ν:ProbabilityMeasure ℝ} {w:NumSpace p→ℂ} {K:NumSpace p→ℝ}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

theorem mul_flip {g f:RankPlane p→ℂ} (sym:∀z,g (flipNum z)=g z)
    (i:Integrable (fun z=>g z*f z)):
    Integrable (fun z=>g z*f (flipNum z)) ∧
    (∫z,g z*f (flipNum z))=∫z,g z*f z:=by
  have h:=flipNum_volume p
  have m:=flipNum_embedding p
  have ig:Integrable (fun z=>g (flipNum z)*f (flipNum z)):=
    (h.integrable_comp_emb m).mpr i
  have e:=h.integral_comp m (fun z=>g z*f z)
  simp only [sym] at ig e
  exact ⟨ig,e⟩

theorem mul_even {g f:RankPlane p→ℂ} (sym:∀z,g (flipNum z)=g z)
    (i:Integrable (fun z=>g z*f z)):
    Integrable (fun z=>g z*((f z+f (flipNum z))/2)) ∧
    (∫z,g z*f z)=∫z,g z*((f z+f (flipNum z))/2):=by
  obtain ⟨i',e⟩:=mul_flip sym i
  simp only [←mul_div_assoc,mul_add]
  refine ⟨(i.add i').div_const _,?_⟩
  rw [integral_div,integral_add i i',e]
  ring

variable [NeZero p]

theorem even_prediction_weight {U:ℝ} {g:RankPlane p→ℂ} (sym:∀z,g (flipNum z)=g z)
    (x:Rows n p) (law:ν=runOneLaw ∨ ν=runTwoLaw) (wt:spectralWeight volume a m n U g):
    Integrable (fun z=>g z*((runApprox ν x z+runApprox ν x (flipNum z))/2)) ∧
    prediction volume g ν x =
      (∫z,g z*((runApprox ν x z+runApprox ν x (flipNum z))/2)).re:=by
  have i:=(actual_error ν x wt (third_integrable law x wt.1 wt.2.1).1).1
  have e:=mul_even (f:=runApprox ν x) sym i
  exact ⟨e.1,congrArg Complex.re e.2⟩

theorem prediction_even [NeZero n] (sym:∀s,w (-s)=w s)
    (x:Rows n p) (law:ν=runOneLaw ∨ ν=runTwoLaw)
    (hn:0≤H) (hf:SmoothBand 4 k n H (boxProfile w χ ψ)):
    let g:=scatterWeight 4 n (boxProfile w χ ψ)
    Integrable (fun z=>g z*((runApprox ν x z+runApprox ν x (flipNum z))/2)) ∧
    predictionBox n w χ ψ ν x =
      (∫z,g z*((runApprox ν x z+runApprox ν x (flipNum z))/2)).re:=by
  obtain ⟨_,_,wt⟩:=spectral_of_smoothBand p zero_lt_one hn 4 k
  exact even_prediction_weight (scatterWeight_even (boxProfile_even sym χ ψ) 4 n)
    x law (wt n _ hf)

#print axioms prediction_even

end SelfNormalized.TwoRunBounds
end
