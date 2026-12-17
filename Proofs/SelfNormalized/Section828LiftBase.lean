import SelfNormalized.Section827TubeWeight
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

/-- A linear numerator direction and an independent frequency vector on
the remaining monomials. The nuisance frequency is not rescaled here. -/
def liftTerm (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (y:Fin p→ℝ):ℝ:=
  lin n (z,0) y + ∑j,v j * rawFeature p 4 j y

def liftOsc (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (x:Rows n p):ℂ:=
  Complex.exp (↑(∑i,liftTerm n z v (x i))*Complex.I)

def liftRow (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (y:Fin p→ℝ):ℂ:=
  Complex.exp (↑(liftTerm n z v y)*Complex.I)

def liftMean (P:RowLaw p) (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ):ℂ:=
  ∫y,liftRow n z v y ∂(P:Measure (Fin p→ℝ))

def liftCoeff (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (i:Fin (liftDim p 4)):ℝ:=
  fill (degreeSlots p 1) z i/√(n:ℝ)+v i

theorem lift_energy (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ)
    (hv:∀j:degreeSlots p 1,v j=0):
    energy (liftCoeff n z v)=firstEnergy (z,0)/n+energy v:=by
  let L:=fill (degreeSlots p 1) z
  have h(i):liftCoeff n z v i^2=L i^2/n+v i^2:=by
    change (L i/√(n:ℝ)+v i)^2=_
    by_cases e:i∈degreeSlots p 1
    · have h0:v i=0:=hv ⟨i,e⟩
      simp [h0,div_pow,sq_sqrt (Nat.cast_nonneg n)]
    simp [show L i=0 from dif_neg e]
  simp only [energy,h,Finset.sum_add_distrib,←Finset.sum_div]
  change energy L/(n:ℝ)+energy v=_
  rw [fill_energy]
  rfl

theorem lift_projection (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (y:Fin p→ℝ):
    liftTerm n z v y=projection (rawFeature p 4) (liftCoeff n z v) y:=by
  rw [liftTerm,lin,←fill_projection]
  simp only [projection,liftCoeff,add_mul,div_mul_eq_mul_div,Finset.sum_add_distrib,←Finset.sum_div]

theorem lift_damping (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z:NumSpace p) (v:Fin (liftDim p 4)→ℝ) (hv:∀j:degreeSlots p 1,v j=0):
    ‖liftMean P n z v‖≤exp (-damping b ρ * min 1 (firstEnergy (z,0)/n)):=by
  have fm:Measurable (liftTerm n z v):=by unfold liftTerm lin rawFeature;fun_prop
  refine ray_damping (P:Measure (Fin p→ℝ)) _ fm bp ru (by unfold firstEnergy; positivity) ?_
  intro j hj
  have he:b^2≤∑i,((j:ℝ)*liftCoeff n z v i)^2:=by
    simp_rw [mul_pow,←Finset.mul_sum]
    change b^2≤(j:ℝ)^2*energy (liftCoeff n z v)
    rw [lift_energy n z v hv]
    exact hj.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by unfold energy;positivity)) (sq_nonneg _))
  have bound:=(rawFeature_gap P gap) (fun i=>(j:ℝ)*liftCoeff n z v i) he
  simp_rw [lift_projection,projection,Finset.mul_sum,←mul_assoc]
  exact bound

#print axioms lift_damping
end SelfNormalized.TwoRunBounds.Pop
end
