import SelfNormalized.Section828Design
import SelfNormalized.Section828Global
import SelfNormalized.Section828JointReality
import SelfNormalized.Section828GaussResult
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable [NeZero p] [NeZero n] {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}
  {d₀:Rows n p} {D N J K F C A :ℝ} {Mol:NumSpace p→ℝ}

theorem anchor_response (ep:0<η) (lip:JetLip w χ η c V d₀)
    (sym:∀s,w (-s)=w s) (ht:t∈Icc η (1-η)) (x:Rows n p):
    (∫z,anchored w χ d₀ t z * evenDiff z x).re = faceTrial w χ d₀ t x-gaussValue w χ d₀ t x:=by
  have h:=translation (center d₀) (lip.1 _ (jet_in_area ep ht))
  have ev (z:RankPlane p):anchored w χ d₀ t (flipNum z)=anchored w χ d₀ t z:=by
    have eq:planePair (flipNum z) (center d₀)=planePair z (center d₀):=by
      simp [planePair,flipNum,center]
    unfold anchored translate jetBand
    rw [eq,scatterWeight_even (boxProfile_even sym _ _) 4 n]
  exact even_response h ev x

theorem rank_model (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (ep:0<η)
    (bn:0≤B) (vn:0≤V) (hn:0≤H)
    (sym:∀s,w (-s)=w s)
    (smooth:∀t∈Icc η (1-η),SmoothBand 4 (scatterOrder p) n H (boxProfile w χ (chartWidth d₀ t)))
    (lip:JetLip w χ η (doubleRate b ρ) V d₀)
    (bd:∀x,∀t∈Icc η (1-η), |globalMark w χ d₀ t x|≤B ∧
      ∀s∈Icc η (1-η),|globalMark w χ d₀ t x-globalMark w χ d₀ s x|≤B*|t-s|)
    (face:∀a∈Icc η (1-η), Integrable (faceTrial w χ d₀ a) (sample P n) ∧
      (∫x,|({y:Rows n p|rawRank y≤a}:Set _).indicator (fun _=>(1:ℝ)) x-faceTrial w χ d₀ a x|
        ∂sample P n)≤L/(n:ℝ)^2)
    (plain:∀a∈Icc η (1-η), Integrable (gaussValue w χ d₀ a) (sample P n) ∧
      (∫x,|gaussValue w χ d₀ a x-a| ∂sample P n)≤T/(n:ℝ)^2):
    RankModel P n η B (rankPrice P (doubleRate b ρ) B V L T) (globalMark w χ d₀):=by
  have wt(t)(ht:t∈Icc η (1-η)):spectralWeight volume (doubleRate b ρ) (planeDegree p) n V
      (anchored w χ d₀ t):=translation (center d₀) (lip.1 _ (jet_in_area ep ht))
  have ms(t)(ht:t∈Icc η (1-η)):=globalMark_meas (w:=w) (χ:=χ) (d₀:=d₀) (a:=t) (wt t ht).1
  refine ⟨ms,fun t ht x=>(bd x t ht).1,fun t ht s hs x=>(bd x t ht).2 s hs,?_,?_⟩
  · intro t ht v hv
    have z:=contrast std hm gap bp ru bn vn zero_le_one
      (show spectralWeight volume (doubleRate b ρ) (planeDegree p) n (V*1) (anchored w χ d₀ t)
        from by rw [mul_one];exact wt t ht)
      (wt v hv) (ms t ht) (fun x=>by rw [mul_one];exact (bd x t ht).1)
      (fun _=>rfl) (anchor_response ep lip sym hv) (face v hv).1 (plain v hv).1
      (face v hv).2 (plain v hv).2
    rw [mul_one] at z
    exact z
  intro t ht s hs v hv
  exact contrast std hm gap bp ru bn vn (abs_nonneg (t-s))
    (anchor_diff ep lip ht hs) (wt v hv) ((ms t ht).sub (ms s hs))
    (fun x=>(bd x t ht).2 s hs)
    (globalMark_sub hn (smooth t ht) (smooth s hs))
    (anchor_response ep lip sym hv) (face v hv).1 (plain v hv).1 (face v hv).2 (plain v hv).2

#print axioms rank_model

end SelfNormalized.TwoRunBounds.Pop
end
