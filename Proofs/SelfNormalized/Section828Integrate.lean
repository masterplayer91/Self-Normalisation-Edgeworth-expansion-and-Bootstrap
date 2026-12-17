import SelfNormalized.Section828JointCF
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n] {g h:RankPlane p→ℂ}

def weightedCost (a:ℝ) (m:ℕ) (U:ℝ):ℝ:=U*(expCost a m+1)
theorem envelope_estimate (ap:0<a) (un:0≤U) (wg:spectralWeight volume a m n U g):
    Integrable (fun z=>‖g z‖ * jointEnvelope a n z) volume ∧
    (∫z,‖g z‖ * jointEnvelope a n z) ≤ weightedCost a m U:=by
  have q(z:RankPlane p):‖(jointEnvelope a n z:ℂ)‖=jointEnvelope a n z:=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold jointEnvelope;positivity)]
  have r:Measurable (fun z:RankPlane p=>(jointEnvelope a n z:ℂ)):=by
    unfold jointEnvelope freqAmp firstEnergy
    fun_prop
  obtain ⟨i,v⟩:=comb_integral ap un zero_le_one wg r (by intro z; rw [q,one_mul];exact le_rfl)
  have b:=i.norm
  simp only [norm_mul,q,one_mul] at b v
  exact ⟨b,v⟩

theorem joint_cost (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (un:0≤U) (vn:0≤V)
    (wg:spectralWeight volume (doubleRate b ρ) m n U g)
    (wh:spectralWeight volume (doubleRate b ρ) k n V h):
    let d:=doubleRate b ρ
    ‖(∫y:RankPlane p × RankPlane p, g y.1 * h y.2 * jointCF P n y.1 y.2)‖≤
      jointBill P d/(n:ℝ)^2*weightedCost d m U*weightedCost d k V:=by
  intro d
  have dp:=doubleRate_pos bp ru
  have jp:0≤jointBill P d/(n:ℝ)^2:=by unfold jointBill;positivity
  obtain ⟨i,v⟩:=envelope_estimate dp un wg
  obtain ⟨j,q⟩:=envelope_estimate dp vn wh
  let G:=fun z=>‖g z‖ * jointEnvelope d n z
  let H:=fun u=>‖h u‖ * jointEnvelope d n u
  have ab:Integrable (fun y:RankPlane p×RankPlane p=> G y.1 * H y.2) (volume.prod volume):=i.mul_prod j
  have t:(∫y:RankPlane p×RankPlane p, G y.1 * H y.2)=(∫z,G z)*(∫u,H u):=by
    refine (integral_prod _ ab).trans ?_
    simp_rw [integral_const_mul,integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_of_nonneg
    (ae_of_all _ fun _=>norm_nonneg _) (ab.const_mul (jointBill P d/(n:ℝ)^2)) ?_).trans ?_)
  · filter_upwards with y
    rw [norm_mul,norm_mul]
    exact (mul_le_mul_of_nonneg_left (joint_cf_bound (n:=n) std hm gap bp ru y.1 y.2)
      (by positivity:0≤‖g y.1‖*‖h y.2‖)).trans_eq (by unfold G H d;ring)
  · change (∫y:RankPlane p×RankPlane p, jointBill P d/(n:ℝ)^2*(G y.1*H y.2))≤_
    rw [integral_const_mul,t,←mul_assoc]
    refine mul_le_mul (mul_le_mul_of_nonneg_left v jp) q (integral_nonneg ?_) ?_
    · intro u;unfold H jointEnvelope;positivity
    · have xp:=expCost_pos dp m
      unfold weightedCost d at *
      positivity

end SelfNormalized.TwoRunBounds.Pop
end
