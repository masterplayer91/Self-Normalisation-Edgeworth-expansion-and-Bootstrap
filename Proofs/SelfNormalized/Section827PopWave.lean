import SelfNormalized.Section827PopGap
import SelfNormalized.Section826BoxSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

/-- Linear and quadratic parts of the uncentered population phase, with
the two distinct natural scales retained throughout the interpolation. -/
def lin (n:ℕ) (z:RankPlane p) (x:Fin p→ℝ):ℝ:=
  (∑ i,z.1 i*rawFeature p 4 i x)/√(n:ℝ)
def quad (n:ℕ) (z:RankPlane p) (x:Fin p→ℝ):ℝ:=
  (∑ i,z.2 i*rawFeature p 4 i x)/(n:ℝ)
def actual (P:RowLaw p) (n:ℕ) (z:RankPlane p):ℂ:=
  phi (P:Measure (Fin p→ℝ)) (fun x=>lin n z x+quad n z x)
def coeff (n:ℕ) (z:RankPlane p) (i:Fin (liftDim p 4)):ℝ:=
  fill (degreeSlots p 1) z.1 i/√(n:ℝ)+fill (degreeSlots p 2) z.2 i/(n:ℝ)

theorem energy_coeff (n:ℕ) (z:RankPlane p):
    energy (coeff n z)=firstEnergy z/(n:ℝ)+(∑ i,z.2 i^2)/(n:ℝ)^2:=by
  let L:=fill (degreeSlots p 1) z.1
  let Q:=fill (degreeSlots p 2) z.2
  have h (i):coeff n z i^2=L i^2/n+Q i^2/(n:ℝ)^2:=by
    have nz: L i=0 ∨ Q i=0:=by
      by_cases k:i∈degreeSlots p 1
      · have z:i∉degreeSlots p 2:=fun e=>by
          have a:=(Finset.mem_filter.mp k).2
          have b:=(Finset.mem_filter.mp e).2
          omega
        exact Or.inr (dif_neg z)
      exact Or.inl (dif_neg k)
    change (L i/√(n:ℝ)+Q i/n)^2=_
    rcases nz with e|e <;> simp [e,div_pow,sq_sqrt (Nat.cast_nonneg n)]
  simp only [energy,h,Finset.sum_add_distrib,←Finset.sum_div]
  change energy L/(n:ℝ)+energy Q/(n:ℝ)^2=_
  rw [fill_energy,fill_energy];rfl

theorem wave (n:ℕ) (z:RankPlane p) (x:Fin p→ℝ):
    lin n z x+quad n z x=projection (rawFeature p 4) (coeff n z) x:=by
  rw [lin,quad,←fill_projection,←fill_projection]
  simp only [projection,coeff,add_mul,div_mul_eq_mul_div,Finset.sum_add_distrib,←Finset.sum_div]

theorem lin_meas (n:ℕ) (z:RankPlane p):Measurable (lin n z):=by
  unfold lin rawFeature;fun_prop
theorem quad_meas (n:ℕ) (z:RankPlane p):Measurable (quad n z):=by
  unfold quad rawFeature;fun_prop

theorem actual_damping (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (n:ℕ) (z:RankPlane p):
    ‖actual P n z‖ ≤ exp (-damping b ρ*min 1 (firstEnergy z/n)):=
  ray_damping _ _ ((lin_meas n z).add (quad_meas n z)) bp ru
    (by unfold firstEnergy; positivity) (by
    intro j hj
    have he: b^2≤∑ i, ((j:ℝ)*coeff n z i)^2:=by
      simp_rw [mul_pow,←Finset.mul_sum]
      change b^2≤(j:ℝ)^2*energy (coeff n z)
      rw [energy_coeff]
      exact hj.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
    have bound:=(rawFeature_gap P gap) (fun i=>(j:ℝ)*coeff n z i) he
    simp_rw [wave,projection,Finset.mul_sum,←mul_assoc];exact bound)

#print axioms actual_damping
end SelfNormalized.TwoRunBounds.Pop
end
