import SelfNormalized.Section817FitDirect
import SelfNormalized.Section818ScatterMGDef
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ c t D Q L H:ℝ}
namespace Scatter
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
variable {A r T σ:ℝ}

def tiltF (d:Vec n) (t r:ℝ) (w:Vec n):=t*U d w+r*V d w
def stat (d:Vec n) (t:ℝ) (w:Vec n):=U d w-t/2*V d w
def phase1 (d:Vec n) (t u:ℝ) (i:Fin n):ℂ:=waveArgument (t*d i) (u*d i)
def phase2 (d:Vec n) (t r u:ℝ) (i:Fin n):ℂ:=waveArgument (-r*d i^2) (u*t/2*d i^2)

theorem phase_fact (ν:ProbabilityMeasure ℝ) (d:Vec n) (t r u:ℝ) :
    (∫w,(exp (tiltF d t r w):ℂ)*Complex.exp ((u:ℂ)*(stat d t w:ℂ)*Complex.I) ∂sample ν n) =
     ((exp (-r):ℂ)*Complex.exp ((u:ℂ)*(t:ℂ)/2*Complex.I))*
       ∏i,tangentWildFactor ν (phase1 d t u i) (phase2 d t r u i):=by
  let z:=phase1 d t u
  let a:=phase2 d t r u
  let g:=fun i (w:ℝ)=>Complex.exp ((w:ℂ)*z i-(w:ℂ)^2*a i)
  have id(w:Vec n):
      (exp (tiltF d t r w):ℂ)*Complex.exp ((u:ℂ)*(stat d t w:ℂ)*Complex.I)=
        ((exp (-r):ℂ)*Complex.exp ((u:ℂ)*(t:ℂ)/2*Complex.I))*(∏i,g i (w i)):=by
    unfold g
    rw [Complex.ofReal_exp,Complex.ofReal_exp,←Complex.exp_sum,←Complex.exp_add,
      ←Complex.exp_add,←Complex.exp_add]
    congr 1
    unfold tiltF stat U V
    push_cast
    simp only [mul_sub,sub_mul,mul_add,add_mul]
    have eq:(∑i, ((w i:ℂ)*z i - (w i:ℂ)^2*a i))=
        (t:ℂ)*(∑i,(d i:ℂ)*w i) + r*(∑i,((d i:ℂ)*w i)^2) +
        u*((∑i,(d i:ℂ)*w i) - (t:ℂ)/2*(∑i,((d i:ℂ)*w i)^2))*Complex.I:=by
      simp only [mul_sub,mul_sum,sum_mul,←sum_sub_distrib,←sum_add_distrib]
      apply sum_congr rfl
      intro i _
      unfold z a phase1 phase2 waveArgument
      push_cast;ring
    rw [eq];ring
  simp_rw [id]
  rw [integral_const_mul]
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  let sf:∀i,@SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume:=fun _=>
    inferInstanceAs (SigmaFinite (ν:Measure ℝ))
  exact congrArg (fun z:ℂ=>((exp (-r):ℂ)*Complex.exp ((u:ℂ)*(t:ℂ)/2*Complex.I))*z)
    (@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>ℝ) g ms sf)

theorem normalization (ν:ProbabilityMeasure ℝ) (d:Vec n) (t r u:ℝ) :
    (∫w,exp (tiltF d t r w) ∂sample ν n)=
      exp (-r)*∏i,mg ν (phase1 d t u i) (phase2 d t r u i):=by
  let g:=fun i w=>exp (tilt (phase1 d t u i) (phase2 d t r u i) w)
  have id(w:Vec n):exp (tiltF d t r w)=exp (-r)*(∏i,g i (w i)):=by
    unfold g
    rw [←exp_sum,←exp_add]
    simp only [tilt,phase1,phase2,waveArgument,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,zero_mul,mul_zero,sub_zero,add_zero]
    simp [tiltF,U,V,mul_pow,mul_sub,mul_sum,sum_sub_distrib,
      sum_add_distrib,←sum_neg_distrib]
    ring_nf
  simp_rw [id]
  rw [integral_const_mul]
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  let sf:∀i,@SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume:=fun _=>
    inferInstanceAs (SigmaFinite (ν:Measure ℝ))
  exact congrArg (fun z:ℝ=>exp (-r)*z)
    (@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) g ms sf)

end Scatter

end OrdinaryWildThreeHalves.EvenFit
