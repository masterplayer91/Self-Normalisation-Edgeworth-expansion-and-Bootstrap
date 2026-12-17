import SixthReplacement
open MeasureTheory Set Real Finset
noncomputable section
namespace SelfNormalized.BootstrapInterpolation

/-- Cauchy–Schwarz in moment form, with the three Bochner integrability
hypotheses needed when the integrating law itself is a fitted empirical law. -/
theorem mixed_square {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f g : Ω → ℝ)
    (a : Integrable (fun x => f x ^ 2) μ) (b : Integrable (fun x => f x * g x) μ)
    (c : Integrable (fun x => g x ^ 2) μ) :
    (∫x,f x*g x ∂μ)^2 ≤ (∫x,f x^2 ∂μ)*(∫x,g x^2 ∂μ) := by
  let A := ∫ x, f x ^ 2 ∂μ
  let B := ∫ x, f x * g x ∂μ
  let C := ∫ x, g x ^ 2 ∂μ
  have a0 : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have c0 : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have quad (t : ℝ) : 0 ≤ A*t^2-2*B*t+C := by
    have pos := integral_nonneg (μ:=μ) (fun x => sq_nonneg (t*f x-g x))
    have eq (x : Ω) : (t*f x-g x)^2=t^2*f x^2-(2*t)*(f x*g x)+g x^2 := by ring
    simp_rw [eq] at pos
    have i₁ : Integrable (fun x=>t^2*f x^2) μ := a.const_mul _
    have i₂ : Integrable (fun x=>(2*t)*(f x*g x)) μ := b.const_mul _
    have i₃ : Integrable (fun x=>t^2*f x^2-(2*t)*(f x*g x)) μ := i₁.sub i₂
    rw [integral_add i₃ c,integral_sub i₁ i₂,integral_const_mul,integral_const_mul] at pos
    dsimp only [A,B,C];linarith only [pos]
  change B^2 ≤ A*C
  by_cases za : A=0
  · rw [za,zero_mul]
    by_cases zb : B=0
    · simp [zb]
    · have e:=quad ((C+1)/(2*B))
      rw [za,zero_mul] at e
      have hh : 2*B*((C+1)/(2*B))=C+1 := by field_simp
      linarith
  · have ap : 0<A := lt_of_le_of_ne a0 (Ne.symm za)
    have e:=mul_nonneg a0 (quad (B/A))
    have z : A*(A*(B/A)^2-2*B*(B/A)+C)=A*C-B^2 := by field_simp [za];ring
    rw [z] at e
    linarith

/-- Exact interpolation for the four signed row differences. The integrated
four-fold third-moment cost needs only a sixth moment and a variance bound. -/
theorem four_cubic_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Ω → ℝ) (wp : ∀x,0≤W x)
    (integ : ∀ k : ℕ, k≤6 → Integrable (fun x=>W x^k) μ) :
    (∫x,W x^3 ∂μ)^4 ≤ (∫x,W x^2 ∂μ)^3 * (∫x,W x^6 ∂μ) := by
  let M (k : ℕ) := ∫x,W x^k ∂μ
  have nonneg (k : ℕ) : 0≤M k := integral_nonneg (fun x=>pow_nonneg (wp x) k)
  have cs (k : ℕ) (hk:k≤3) : (M (k+1))^2 ≤ M 2 * M (2*k) := by
    have h:=mixed_square μ W (fun x=>W x^k) (integ 2 (by decide))
      (by simpa only [pow_succ',Nat.add_comm] using (integ (k+1) (by omega)))
      (by simpa only [←pow_mul,Nat.mul_comm] using (integ (2*k) (by omega)))
    have h₁ (x:Ω) : W x * W x ^ k = W x^(k+1) := (pow_succ' _ _).symm
    have h₂ (x:Ω) : (W x ^ k)^2 = W x^(2*k) := by rw [←pow_mul,Nat.mul_comm]
    simpa only [M,h₁,h₂] using h
  have cc := cs 2 (by decide)
  have dd := cs 3 (by decide)
  change (M 3)^2 ≤ M 2*M 4 at cc
  change (M 4)^2 ≤ M 2*M 6 at dd
  change (M 3)^4 ≤ (M 2)^3*M 6
  calc (M 3)^4 = ((M 3)^2)^2 := by ring
       _ ≤ (M 2*M 4)^2 := pow_le_pow_left₀ (sq_nonneg _) cc _
       _ = (M 2)^2*(M 4)^2 := by ring
       _ ≤ (M 2)^2*(M 2*M 6) := mul_le_mul_of_nonneg_left dd (sq_nonneg _)
       _ = (M 2)^3*M 6 := by ring
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.four_cubic_moments
