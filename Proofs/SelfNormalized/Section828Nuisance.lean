import SelfNormalized.Section828High
import SelfNormalized.Section828LiftResult
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


abbrev Moments (p:ℕ):=Fin (liftDim p 4)→ℝ

def nonlin (x:Rows n p):Moments p:=fun j=>
  if j∈degreeSlots p 1 then 0 else (∑i,rawFeature p 4 j (x i))/(n:ℝ)
def selectNonlin (n:ℕ) (v:Moments p):Moments p:=fun j=>
  if j∈degreeSlots p 1 then 0 else v j/(n:ℝ)
def rawWave (z:NumSpace p) (x:Rows n p):ℂ:=
  Complex.exp (↑(∑i,lin n (z,0) (x i))*Complex.I)
theorem raw_measurable (z:NumSpace p):Measurable (rawWave (n:=n) z):=by
  unfold rawWave lin rawFeature
  fun_prop
theorem nonlin_measurable (n p:ℕ):Measurable (nonlin (n:=n) (p:=p)):=by
  apply measurable_pi_lambda
  intro j
  unfold nonlin
  by_cases h:j∈degreeSlots p 1
  · simp only [if_pos h];exact measurable_const
  simp only [if_neg h]
  unfold rawFeature
  fun_prop

theorem select_zero (n:ℕ) (v:Moments p) (j:degreeSlots p 1):selectNonlin n v j=0:=by
  simp [selectNonlin,j.property]
theorem coupled_wave (v:Moments p) (z:NumSpace p) (x:Rows n p):
    rawWave z x * dualPhase v (nonlin x)=liftOsc z (selectNonlin n v) x:=by
  have eq:∑j,v j*nonlin x j=∑i,∑j,selectNonlin n v j*rawFeature p 4 j (x i):=by
    rw [Finset.sum_comm (f:=fun (i:Fin n) j=>selectNonlin n v j*rawFeature p 4 j (x i))]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h:j∈degreeSlots p 1
    · simp [selectNonlin,nonlin,h]
    simp only [selectNonlin,nonlin,if_neg h,←Finset.mul_sum]
    ring
  rw [rawWave,dualPhase,eq,←Complex.exp_add,liftOsc]
  simp only [liftTerm,Finset.sum_add_distrib,Complex.ofReal_add,add_mul]

def liftCharge (p m:ℕ) (A B L C N F:ℝ):ℝ:=
  N*((L+2*B*C)/(m:ℝ)^2)+
    F*volume.real (Metric.closedBall (0:Moments p) ((m:ℝ)^4))*A

/-- Both estimates allow arbitrary bounded Lipschitz functions of the
sample moments of degrees two through four. -/
theorem nonlinear_damping [NeZero p] (P:RowLaw p) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,∀[NeZero n], ∀m:ℕ,0<m → ∀z:NumSpace p,∀f:Moments p→ℂ,
      ∀B L:ℝ,0≤B → 0≤L → Measurable f → Integrable f volume →
      (∀v,‖f v‖≤B) → (∀v w,‖f v-f w‖≤L*‖v-w‖) →
      let a:=exp (-damping b ρ*min (n:ℝ) (firstEnergy (z,0)))
      let d:=(1+p*|M|)*exp (damping b ρ)/(n:ℝ)^2
      let F:=∫v,‖f v‖
      ‖∫x,rawWave z x*f (nonlin x) ∂sample P n‖≤liftCharge p m a B L C 1 F ∧
      ‖∫x,(sixthWidth x:ℂ)*rawWave z x*f (nonlin x) ∂sample P n‖≤
        liftCharge p m (d*a) B L C ((1+p*M)/(n:ℝ)^2) F:=by
  obtain ⟨C,cp,test⟩:=nuisance_test (Fin (liftDim p 4))
  refine ⟨C,cp,?_⟩
  intro n inst m mp z f B L bn ln fm fi fb fl a d F
  have eq(x:Rows n p):‖rawWave z x‖=1:=Complex.norm_exp_ofReal_mul_I _
  have zi:Integrable (rawWave z) (sample P n):=(integrable_const (1:ℝ)).mono'
    (raw_measurable _).aestronglyMeasurable (ae_of_all _ fun x=>(eq x).le)
  have zm:=raw_measurable (n:=n) z
  have ym:=nonlin_measurable n p
  have ap:0≤a:=by unfold a;positivity
  have dp:0≤d:=by unfold d;positivity
  constructor
  · have b:=test m mp (rawWave z) nonlin f a B L zm zi ym ap bn ln fm fi fb fl (by
      intro v; simp_rw [coupled_wave];exact lift_cf gap bp ru z _ (select_zero _ _))
    simp only [eq,integral_const,measureReal_univ_eq_one,one_smul] at b
    exact b
  let W:=fun x:Rows n p=>(sixthWidth x:ℂ)*rawWave z x
  have we(x:Rows n p):‖W x‖=sixthWidth x:=by
    unfold W; rw [norm_mul,eq,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sixthWidth_pos x),mul_one]
  obtain ⟨wi,v⟩:=sixthWidth_mean (n:=n) P M hm
  have wm:Measurable W:=by have sm:=sixthWidth_measurable (n:=n) (p:=p);unfold W;fun_prop
  have wii:Integrable W (sample P n):=wi.mono' wm.aestronglyMeasurable (ae_of_all _ fun x=>(we x).le)
  have h:=test m mp W nonlin f (d*a) B L wm wii ym (mul_nonneg dp ap) bn ln fm fi fb fl (by
    intro v
    simp only [W,mul_assoc,coupled_wave]
    exact lift_sixth_cf hm gap bp ru z _ (select_zero _ _))
  simp only [we] at h
  exact h.trans (add_le_add (mul_le_mul_of_nonneg_right v (by positivity)) le_rfl)

#print axioms nonlinear_damping

end SelfNormalized.TwoRunBounds.Pop
end
