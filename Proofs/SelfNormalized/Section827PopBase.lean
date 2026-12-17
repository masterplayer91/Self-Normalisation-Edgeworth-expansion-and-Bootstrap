import SelfNormalized.Section827PopMoments
import SelfNormalized.Section824RunGram
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

variable [NeZero p]

/-- The population Gaussian reference inherits a frequency-uniform decay
constant from the stated lifted gap by rescaling its linear projection. -/
theorem base_damping (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (hm:momentBound P 3 M) (n:ℕ) (z:RankPlane p):
    ‖base P n z‖ ≤ exp (-damping b ρ*min 1 (firstEnergy z/n)):=by
  obtain ⟨si,_,vn,_,_⟩:=second_terms hm n z
  let y:=firstEnergy z/n
  have yn:0≤y:=by unfold y firstEnergy;positivity
  have k:(1-ρ)*y≤(b+1)^2*variance P n z:=by
    rcases yn.eq_or_lt with h|h
    · rw [←h,mul_zero]; positivity
    let l:=b/√y
    have hq:l^2*y=b^2:=by
      unfold l;rw [div_pow, sq_sqrt h.le,div_mul_cancel₀ _ h.ne']
    let z':RankPlane p:=(z.1,0)
    let t:=fun i=>l*coeff n z' i
    have hE:b^2≤∑ i,t i^2:=by
      unfold t
      simp_rw [mul_pow,←Finset.mul_sum]
      change b^2≤l^2*energy (coeff n z')
      rw [energy_coeff]
      simpa [z',firstEnergy,y] using hq.symm.le
    have ef: (fun x=>l*lin n z x)=(fun x=>∑i,t i *rawFeature p 4 i x):=by
      funext x
      have v:=congrArg (fun s=>l*s) (wave n z' x)
      simp only [projection,Finset.mul_sum,←mul_assoc,z',quad,Pi.zero_apply,zero_mul,
        Finset.sum_const_zero,zero_div,add_zero] at v
      exact v
    have hd:1-ρ≤l^2*variance P n z:=by
      refine energy_of_gap _ (fun x=>l*lin n z x) (lin n z) ((lin_meas n z).const_mul l)
        si Set.univ MeasurableSet.univ ?_ l (fun _ _=>rfl) ?_
      · simp;linarith
      rw [ef];exact (rawFeature_gap P gap) t hE
    calc
      _ ≤ (l^2*variance P n z)*y:=mul_le_mul_of_nonneg_right hd h.le
      _ = (l^2*y)*variance P n z:=by ring
      _ ≤ _:= by rw [hq];exact mul_le_mul_of_nonneg_right (by nlinarith) vn
  simp only [base,Complex.norm_exp,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div,neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (min_le_right 1 y) (damping_pos bp ru).le).trans ?_
  unfold damping
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)];linarith

#print axioms base_damping
end SelfNormalized.TwoRunBounds.Pop
end
