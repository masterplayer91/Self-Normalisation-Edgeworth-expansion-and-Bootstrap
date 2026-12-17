import OrdinaryFittedCrossing
import ThirdMomentStrip
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments EmpiricalThird

/-- Concatenation of two actual independent ordered samples preserves the
ordered iid law for m+k rows, including odd total sizes. -/
def glue {X:Type*} [MeasurableSpace X] (m k:ℕ) :
    ((Fin m→X)×(Fin k→X)) ≃ᵐ (Fin (m+k)→X):=
  (MeasurableEquiv.sumPiEquivProdPi (fun _:Fin m ⊕ Fin k=>X)).symm.trans
    (MeasurableEquiv.piCongrLeft (fun _:Fin (m+k)=>X) finSumFinEquiv)

theorem glue_preserves {X:Type*}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ](m k:ℕ):
    MeasurePreserving (glue (X:=X) m k)
      ((Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin k=>μ)))
      (Measure.pi (fun _:Fin (m+k)=>μ)):=
  (measurePreserving_piCongrLeft (fun _:Fin (m+k)=>μ) finSumFinEquiv).comp
    (measurePreserving_sumPiEquivProdPi_symm (fun _:Fin m ⊕ Fin k=>μ))

/-- Optimizing the Fejér window after translating an arbitrary-mean scalar
row gives a common-width estimate for all faces and for unequal fold sizes. -/
theorem uncentered_iid_strip {X:Type*}[MeasurableSpace X](μ:Measure X)[IsProbabilityMeasure μ]
    (Y:X→ℝ)(b:ℝ)(mY:Measurable Y)(i₁:Integrable (fun x=>Y x-b) μ)
    (i₂:Integrable (fun x=>(Y x-b)^2) μ)(i₃:Integrable (fun x=>|Y x-b|^3) μ)
    (zero:(∫x,Y x-b ∂μ)=0){s v K J α h:ℝ}(sp:0<s)(vs:s≤v)(vK:v≤K)
    (variance:(∫x,(Y x-b)^2 ∂μ)=v)(bound:(∫x,|Y x-b|^3 ∂μ)≤J)
    (hp:0<h)(ap:0<α)(m:ℕ)(portion:α≤(m:ℝ)*h^2)(t w:ℝ)(wp:0≤w):
    let A:=2*sqrt (Real.pi/(α*s/4))
    (Measure.pi (fun _:Fin m=>μ)).real {z| |h*(∑i,Y (z i))-t|≤w}≤
      (2*A)*w + A*h*(sqrt K+16*J/s):=by
  intro A
  let d:=h*(m:ℝ)*b
  have eqset:{z:Fin m→X| |h*(∑i,Y (z i))-t|≤w}=
      {z:Fin m→X| |h*(∑i,(Y (z i)-b))-(t-d)|≤w}:=by
    ext z;dsimp only [Set.mem_setOf_eq,d]
    rw [Finset.sum_sub_distrib];simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [show h*((∑i,Y (z i))-(m:ℝ)*b)-(t-h*(m:ℝ)*b)=h*(∑i,Y (z i))-t by ring]
  rw [eqset]
  have H:=actual_iid_strip μ (fun x=>Y x-b) (mY.sub measurable_const) i₁ i₂ i₃ zero (sp.trans_le vs) variance m hp ap portion (t-d) w wp
  apply H.trans
  let M:=∫x,|Y x-b|^3 ∂μ
  have mpos:0≤M:=integral_nonneg (fun x=>by positivity)
  have mf : M / v ≤ J/s:=(div_le_div_of_nonneg_left mpos sp vs).trans
    (div_le_div_of_nonneg_right bound sp.le)
  have bk:sqrt v≤sqrt K:=sqrt_le_sqrt vK
  have cs:2*sqrt (Real.pi/(α*v/4))≤A:=by
    exact mul_le_mul_of_nonneg_left (sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le
      (by positivity:0<α*s/4) (by linarith only [mul_le_mul_of_nonneg_left vs ap.le]))) (by norm_num)
  have w1:2*w+h*sqrt v+16*h*M/v≤2*w+h*(sqrt K+16*J/s):=by
    have z:=mul_le_mul_of_nonneg_left mf (by positivity:0≤16*h)
    rw [←mul_div_assoc,←mul_div_assoc] at z
    rw [show h*(sqrt K+16*J/s)=h*sqrt K+16*h*J/s by ring]
    linarith only [z,mul_le_mul_of_nonneg_left bk hp.le]
  have nn:0≤2*w+h*sqrt v+16*h*M/v:=by
    have vp:=sp.trans_le vs;positivity
  have A0:0≤A:=by dsimp [A];positivity
  exact (mul_le_mul cs w1 nn A0).trans_eq (by ring)
end SelfNormalized.OrdinaryCLT
