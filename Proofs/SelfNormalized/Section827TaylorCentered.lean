import SelfNormalized.Section827TaylorMotion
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
variable {ν:ProbabilityMeasure ℝ} {η c K B U C r V:ℝ}

theorem jet_run_le (law:runPair ν r):|r|≤5:=by
  rcases law with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [abs_of_nonneg]

/-- Close both boundary errors around the unshifted correction. -/
theorem jet_centered (law:runPair ν r)
    (design:EvenDesign w χ η c K H B U C x)
    (lip:JetLip w χ η c V x)
    (ep:0<η) (cp:0<c) (kn:0≤K) (un:0≤U) (vp:0<V) (tn:0≤T) (hn:0≤H)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s)
    (le:1/(n:ℝ)^2≤η/(16*p)) {t:ℝ} (ht:t∈Icc η (1-η)):
    |fittedRankCDF ν x t-(t+jetAdjustment (jetBand w χ x (t,0)) r x)|≤
      (fitCost p K c U C T+jetSlope p K c V)*sixthWidth x:=by
  let d:=1/(n:ℝ)^2
  have dn:0≤d:=by unfold d;positivity
  have eq:jetBand w χ x (t,-d)=
      scatterWeight 4 n (boxProfile w χ (inset n (chartWidth x t))):=by
    unfold jetBand inset
    simp only [sub_eq_add_neg,d]
  have l:=lip.shift design ep kn cp vp (jet_run_le law) le (d:=-d) ht
    (by rw [abs_neg,abs_of_nonneg dn])
  have u:=lip.shift design ep kn cp vp (jet_run_le law) le (d:=d) ht
    (by rw [abs_of_nonneg dn])
  have hit:=jet_fitted law design ep cp kn un tn hn q sym t ht
  dsimp only at hit
  rw [←eq] at hit
  have eq':jetBand w χ x (t,d)=
      scatterWeight 4 n (boxProfile w χ (outset n (chartWidth x t))):=rfl
  rw [←eq'] at hit
  rw [add_mul,abs_le]
  exact ⟨by linarith only [hit.1,(abs_le.mp l).1],by linarith only [hit.2,(abs_le.mp u).2]⟩

end SelfNormalized.TwoRunBounds
end
