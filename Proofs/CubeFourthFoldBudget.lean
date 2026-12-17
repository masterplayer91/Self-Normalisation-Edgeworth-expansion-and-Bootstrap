import RawTrialCoordinate
import OrdinaryFaceAlgebra
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion
open PolynomialBandShift (Frame)

def fourthWidth {Ω:Type*}{m:ℕ}(h:ℝ)(r:Ω→ℝ)(x:Fin m→Ω):ℝ :=
  h^2 + ∑i,(h*r (x i))^4

theorem fourthWidth_glue {Ω:Type*}[MeasurableSpace Ω]{m l:ℕ}(h:ℝ)(r:Ω→ℝ)
    (z:(Fin m→Ω)×(Fin l→Ω)):
    fourthWidth h r (OrdinaryCLT.glue m l z)≤fourthWidth h r z.1+fourthWidth h r z.2:=by
  unfold fourthWidth
  rw [OrdinaryCLT.sum_glue z (fun y=>(h*r y)^4)]
  linarith [sq_nonneg h]

theorem model_integrable_fourth {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β:ℝ}
    (z:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β):
    Integrable (fun x=>((sqrt (n:ℝ))⁻¹*r x)^4) μ:=by
  let h:=(sqrt (n:ℝ))⁻¹
  apply (integrable_const (μ:=μ) (B^4)).mono' ((z.rm.const_mul h).pow_const (4:ℕ)).aestronglyMeasurable
  exact ae_of_all _ fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr (sqrt_nonneg _)) (zero_le_one.trans (z.envelope x).1)) (z.envelope x).2.1 _

theorem fourthWidth_formula {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (m:ℕ)(h:ℝ)(r:Ω→ℝ)(rm:Measurable r)(ir:Integrable (fun x=>(h*r x)^4) μ):
    let P:=Measure.pi (fun _:Fin m=>μ)
    Measurable (fourthWidth (m:=m) h r) ∧ (∀x:Fin m→Ω,0≤fourthWidth h r x) ∧
    Integrable (fourthWidth (m:=m) h r) P ∧ (∫x,fourthWidth h r x ∂P)=h^2+(m:ℝ)*∫x,(h*r x)^4 ∂μ:=by
  intro P
  let g:=fun x=>(h*r x)^4
  have gm:Measurable g:=(rm.const_mul h).pow_const _
  have ip(i:Fin m):Integrable (fun x:Fin m→Ω=>g (x i)) P:=
    ((EmpiricalMoments.projection_preserves μ i).integrable_comp gm.aestronglyMeasurable).mpr ir
  have eq(i:Fin m):(∫x:Fin m→Ω,g (x i) ∂P)=∫x,g x ∂μ:=by
    have e:=integral_map (μ:=P) (measurable_pi_apply i).aemeasurable gm.aestronglyMeasurable
    rw [(EmpiricalMoments.projection_preserves μ i).map_eq] at e;exact e.symm
  have ins:=integrable_finset_sum Finset.univ (fun i _=>ip i)
  refine ⟨by unfold fourthWidth;fun_prop,fun x=>by unfold fourthWidth;positivity,(integrable_const _).add ins,?_⟩
  change (∫x:Fin m→Ω,h^2+∑i,g (x i) ∂P)=_
  rw [integral_add (integrable_const _) ins,integral_finset_sum _ (fun i _=>ip i)]
  simp_rw [eq]
  simp [P,g]

theorem model_mark_variance {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β:ℝ}
    (z:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β):
    let h:=(sqrt (n:ℝ))⁻¹
    let Y:=markRows X (A*A.transpose)
    h^4*(n:ℝ)*(∑i,∫x,(Y x i)^2 ∂μ) ≤ ((numMarks p:ℝ)*(1+U)^2)*β:=by
  intro h Y
  have U0:0≤U:=(norm_nonneg _).trans z.entries
  have H0:0≤1+U:=by linarith
  obtain ⟨mem,_⟩:=squareMark_i μ X (A*A.transpose) z.xm z.fourth z.centered z.gram
  have ir:=model_integrable_fourth μ X r A F z
  have per(i:Fin (numMarks p)):h^4*(∫x,(Y x i)^2 ∂μ)≤(1+U)^2*∫x,(h*r x)^4 ∂μ:=by
    have pw(x):h^4*(Y x i)^2≤(1+U)^2*(h*r x)^4:=by
      have ri:1≤r x:=(z.envelope x).1
      have rz:0≤r x:=zero_le_one.trans ri
      have r2:1≤r x^2:=by nlinarith only [ri,sq_nonneg (r x-1)]
      have coord(j:Fin p):|X x j|≤r x:=(norm_le_pi_norm (X x) j).trans (z.envelope x).2.2
      have bnd:|Y x i|≤(1+U)*r x^2:=by
        dsimp only [Y,markRows]
        cases w:(slot p).symm i with
        | inr j=>exact (coord j).trans (by nlinarith only [mul_nonneg U0 (sq_nonneg (r x)),sq_nonneg (r x-1),ri])
        | inl k=>
          have v:|X x k.1*X x k.2|≤r x^2:=by
            rw [abs_mul,pow_two];exact mul_le_mul (coord _) (coord _) (abs_nonneg _) rz
          have ent:|(A*A.transpose) k.1 k.2|≤U:=
            ((norm_le_pi_norm ((A*A.transpose) k.1) k.2).trans (norm_le_pi_norm (fun i j=>(A*A.transpose) i j) k.1)).trans z.entries
          exact (abs_sub _ _).trans (by nlinarith only [v,ent,mul_le_mul_of_nonneg_left r2 U0])
      have h2:=pow_le_pow_left₀ (abs_nonneg _) bnd 2
      rw [sq_abs,mul_pow,←pow_mul] at h2
      rw [mul_pow]
      calc _ ≤ h^4*((1+U)^2*r x^4):=mul_le_mul_of_nonneg_left h2 (by positivity)
           _ = _ :=by ring
    have e:=integral_mono ((mem i).integrable_sq.const_mul (h^4)) (ir.const_mul ((1+U)^2)) pw
    simpa only [integral_const_mul] using e
  have allb:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>per i)
  rw [←Finset.mul_sum] at allb
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at allb
  have e:=mul_le_mul_of_nonneg_left allb (Nat.cast_nonneg n:0≤(n:ℝ))
  have s:=mul_le_mul_of_nonneg_left z.kurtosis (mul_nonneg (Nat.cast_nonneg (numMarks p)) (sq_nonneg (1+U)))
  dsimp only [h] at e ⊢
  linarith only [e,s]
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_mark_variance
