import SelfNormalized.Section827PopMixTransfer
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalReservoir (form form_dev)
variable [NeZero p] {D κ:ℝ} {R:Entries p} {x:Rows n p}
def coord (z:RankPlane p) (i:Fin p):ℝ:=z.1 (linearSlot i)

theorem projected_sum (x:Rows n p) (z:RankPlane p) (i:Fin n):
    phaseS x z i = ∑j,coord z j*normalizedRows x i j:=by
  unfold phaseS
  rw [←(linearEquiv p).sum_comp (fun j=>z.1 j *rawFeature p 4 j (x i))]
  simp only [coord,normalizedRows,←mul_div_assoc,←Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro j _
  change z.1 (linearSlot j)*rawFeature p 4 (linearSlot j) (x i)=_
  rw [raw_linearSlot]

theorem projection_form (x:Rows n p) (z:RankPlane p):
    ∑i, phaseS x z i ^2=form (scatterEntry (normalizedRows x)) (coord z):=by
  simp only [projected_sum,sq,form,scatterEntry,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro k _
  refine Finset.sum_congr rfl ?_
  intro i _
  ring

theorem gauss_decay (cor:Correlation R κ U) (kp:0<κ)
    (dn:0≤D) (ds:(p:ℝ)*D≤κ/2) (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    (z:RankPlane p):
    ‖gaussCF x z‖ ≤ exp (-(κ/4)*min (n:ℝ) (firstEnergy z)):=by
  have close:∀i j,|scatterEntry (normalizedRows x) i j-R i j|≤D:=by
    intro i j
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using
      (norm_le_pi_norm ((scatterEntry (normalizedRows x)-R) i) j).trans
        ((norm_le_pi_norm (scatterEntry (normalizedRows x)-R) i).trans near)
  have h:=form_dev _ R (coord z) dn close
  have k:=(cor.spec (coord z)).1
  simp only [SelfNormalized.GaussianOrthant.bil,←mul_assoc,Matrix.of_apply] at k
  change κ*SelfNormalized.EmpiricalReservoir.energy (coord z)≤form R (coord z) at k
  have e:SelfNormalized.EmpiricalReservoir.energy (coord z)=firstEnergy z:=
    (linearEquiv p).sum_comp (fun i=>z.1 i^2)
  rw [e] at h k
  have en:0≤firstEnergy z:=by unfold firstEnergy;positivity
  simp only [gaussCF,gaussArm,rowNormal,←Complex.ofReal_prod,←Real.exp_sum,←Finset.sum_div,
    Finset.sum_neg_distrib,projection_form,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),exp_le_exp]
  linarith only [k,(abs_le.mp h).1,mul_le_mul_of_nonneg_right ds en,
    mul_le_mul_of_nonneg_left (min_le_right (n:ℝ) (firstEnergy z)) kp.le]

#print axioms gauss_decay
end SelfNormalized.TwoRunBounds.Pop
end
