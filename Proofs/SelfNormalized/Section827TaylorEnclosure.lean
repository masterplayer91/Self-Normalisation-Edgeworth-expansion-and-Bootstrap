import SelfNormalized.Section827SymmetryDesign
import SelfNormalized.Section827TaylorGaussian
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {J:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}

variable [NeZero n] [NeZero p]
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r:ℝ}

/-- Transfer a uniform integral approximation of a band to both fitted
rank inequalities. The two boundary profiles are kept separate. -/
theorem jet_sandwich
    (law:runPair ν r) (design:EvenDesign w χ η c K H B U C x)
    (ep:0<η) (tn:0≤T) (hn:0≤H) (q:KernelLaw n T w J)
    (t:ℝ) (ht:t∈Icc η (1-η))
    (R:(RankPlane p→ℂ)→ℝ) (L:ℝ)
    (est:∀ψ:ScatterSpace p→NumSpace p,EvenProfile w χ n c H U ψ →
      let g:=scatterWeight 4 n (boxProfile w χ ψ)
      |prediction volume g ν x - ((∫z,g z*gaussCF x z).re+R g)|≤L*sixthWidth x):
    let F:=C+(T+16*p+L)
    t+R (scatterWeight 4 n (boxProfile w χ (inset n (chartWidth x t))))-F*sixthWidth x≤
        fittedRankCDF ν x t ∧
    fittedRankCDF ν x t≤
      t+R (scatterWeight 4 n (boxProfile w χ (outset n (chartWidth x t))))+F*sixthWidth x:=by
  have ht0:=ep.trans_le ht.1
  have ht1:t<1:=by linarith only [ep,ht.2]
  have hν:ν=runOneLaw ∨ ν=runTwoLaw:=law.imp And.left And.left
  obtain ⟨lo,hi⟩:=design.fit ν hν t ht
  have ss:1/(n:ℝ)^2≤sixthWidth x:=by
    unfold sixthWidth
    apply le_add_of_nonneg_right
    positivity
  have er(ψ:ScatterSpace p→NumSpace p)(h:EvenProfile w χ n c H U ψ)
      (close:∀i,|ψ 0 i-exactWidth x t 0 i|≤1/(n:ℝ)^2):
      |predictionBox n w χ ψ ν x - (t+R (scatterWeight 4 n (boxProfile w χ ψ)))|
        ≤(T+16*p+L)*sixthWidth x:=by
    have g:=gaussian_box q tn hn h.1 design.unit close ht0 ht1 design.floor
    have g':(T+16*p)/(n:ℝ)^2≤(T+16*p)*sixthWidth x:=by
      rw [←mul_one_div]
      exact mul_le_mul_of_nonneg_left ss (by positivity)
    have gj:=abs_le.mp (g.trans g')
    have ej:=abs_le.mp (est ψ h)
    unfold predictionBox
    rw [add_mul]
    exact abs_le.mpr ⟨by linarith only [gj.1,ej.1],by linarith only [gj.2,ej.2]⟩
  have np:0≤1/(n:ℝ)^2:=by positivity
  have l:=er _ (design.inner t ht) (by
    intro i
    rw [inset,design.center t ht,sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg np])
  have u:=er _ (design.outer t ht) (by
    intro i
    rw [outset,design.center t ht,add_sub_cancel_left,abs_of_nonneg np])
  unfold lowerPrediction at lo
  unfold upperPrediction at hi
  dsimp only
  rw [add_mul C]
  constructor
  · linarith only [lo,(abs_le.mp l).1]
  · linarith only [hi,(abs_le.mp u).2]

end SelfNormalized.TwoRunBounds
end
