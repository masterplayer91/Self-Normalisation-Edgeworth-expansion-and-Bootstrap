import SelfNormalized.Section827SymmetryBase
import SelfNormalized.Section826BoxProduct
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}


theorem flipNum_volume (p:ℕ):
    MeasurePreserving (flipNum (p:=p)) (volume:Measure (RankPlane p)) volume:=
  (Measure.measurePreserving_neg (volume:Measure (NumSpace p))).prod
    (MeasurePreserving.id (volume:Measure (ScatterSpace p)))

theorem flipNum_embedding (p:ℕ):MeasurableEmbedding (flipNum (p:=p)):=by
  let e:RankPlane p ≃ᵐ RankPlane p:=
    { toFun:=flipNum, invFun:=flipNum
      left_inv:=flipNum_flipNum, right_inv:=flipNum_flipNum
      measurable_toFun:=(flipNum_volume p).measurable
      measurable_invFun:=(flipNum_volume p).measurable }
  exact e.measurableEmbedding

theorem rectFourier_even (s d:NumSpace p):rectFourier (-s) d=rectFourier s d:=by
  let f:=fun u:NumSpace p=>Complex.exp (-((↑(∑i,s i*u i):ℂ)*Complex.I))
  have q:=(Measure.measurePreserving_neg (volume:Measure (NumSpace p))).setIntegral_preimage_emb
    (Homeomorph.neg _).measurableEmbedding f (Icc (-d) d)
  have pre:(fun u:NumSpace p=>-u) ⁻¹' Icc (-d) d=Icc (-d) d:=by
    ext u
    change (-d≤-u ∧ -u≤d) ↔ (-d≤u ∧ u≤d)
    rw [neg_le_neg_iff,neg_le, and_comm]
  change (∫u in (fun u:NumSpace p=>-u) ⁻¹' Icc (-d) d,f (-u))=_ at q
  rw [pre] at q
  simpa only [f,rectFourier,Pi.neg_apply,neg_mul,mul_neg] using q

theorem boxProfile_even {w:NumSpace p→ℂ} (sym:∀s,w (-s)=w s)
    (χ:ScatterSpace p→ℝ) (ψ:ScatterSpace p→NumSpace p) (z:RankPlane p):
    boxProfile w χ ψ (flipNum z)=boxProfile w χ ψ z:=by
  simp only [boxProfile,flipNum,sym,rectFourier_even]

theorem scatterWeight_even {f:RankPlane p→ℂ} (sym:∀z,f (flipNum z)=f z)
    (m n:ℕ) (z:RankPlane p):
    scatterWeight m n f (flipNum z)=scatterWeight m n f z:=by
  have h:(fun u=>f (-z.1,u))=(fun u=>f (z.1,u)):=funext fun u=>sym (z.1,u)
  simp only [scatterWeight,flipNum,norm_neg,h]

#print axioms rectFourier_even
#print axioms scatterWeight_even

end SelfNormalized.TwoRunBounds
end
