import SelfNormalized.Section828JointFubini
import SelfNormalized.Section828JointNeg
import SelfNormalized.Section828Integrate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}


open scoped ComplexConjugate
variable [NeZero p] [NeZero n] {g h:RankPlane p→ℂ}

theorem product_real {X:Type*} [MeasurableSpace X] {Q:Measure X}
    {f g:X→ℂ} {C:ℝ}
    (i:Integrable (fun x=>f x*g x) Q) (j:Integrable (fun x=>f x*conj (g x)) Q)
    (u:‖∫x,f x*g x ∂Q‖≤C) (v:‖∫x,f x*conj (g x) ∂Q‖≤C):
    Integrable (fun x=>(f x).re*(g x).re) Q ∧ |∫x,(f x).re*(g x).re ∂Q|≤C:=by
  let a:=fun x=>(f x*g x).re
  let b:=fun x=>(f x*conj (g x)).re
  have ai:Integrable a Q:=i.re
  have bi:Integrable b Q:=j.re
  have ab:Integrable (fun x=>a x+b x) Q:=ai.add bi
  have p:|∫x,a x ∂Q|≤C:=by
    have e:(∫x,a x ∂Q)=(∫x,f x*g x ∂Q).re:=integral_re i
    rw [e];exact (Complex.abs_re_le_norm _).trans u
  have q:|∫x,b x ∂Q|≤C:=by
    have e:(∫x,b x ∂Q)=(∫x,f x*conj (g x) ∂Q).re:=integral_re j
    rw [e];exact (Complex.abs_re_le_norm _).trans v
  have eq:(fun x=>(f x).re*(g x).re)=(fun x=>(a x+b x)/2):=by
    funext x
    simp only [a,b,Complex.mul_re,Complex.conj_re,Complex.conj_im]
    ring
  rw [eq,integral_div,integral_add ai bi]
  refine ⟨ab.div_const _,?_⟩
  rw [abs_div,abs_of_pos (by norm_num: (0:ℝ)<2),div_le_iff₀ (by norm_num)]
  exact (abs_add_le ..).trans ((add_le_add p q).trans_eq (mul_two _).symm)

/-- The two Fourier weights are tested on the same sample. -/
theorem joint_real (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1) (un:0≤U) (vn:0≤V)
    (wg:spectralWeight volume (doubleRate b ρ) m n U g)
    (wh:spectralWeight volume (doubleRate b ρ) k n V h):
    let d:=doubleRate b ρ
    let f:=fun x:Rows n p=>(∫z,g z*markJet z x).re*(∫u,h u*evenDiff u x).re
    Integrable f (sample P n) ∧ |∫x,f x ∂sample P n|≤
      jointBill P d/(n:ℝ)^2*weightedCost d m U*weightedCost d k V:=by
  intro d f
  have i:=joint_fubini hm wg wh
  have j:=joint_fubini hm wg (spectral_reflected wh)
  have l:=joint_cost std hm gap bp ru un vn wg wh
  have r:=joint_cost std hm gap bp ru un vn wg (spectral_reflected wh)
  rw [←i.2.2] at l
  rw [←j.2.2] at r
  have u:=j.1
  simp_rw [reflected_response] at u r
  exact product_real (f:=fun x=>∫z,g z*markJet z x)
    (g:=fun x=>∫z,h z*evenDiff z x) i.1 u l r

#print axioms joint_real

end SelfNormalized.TwoRunBounds.Pop
end
