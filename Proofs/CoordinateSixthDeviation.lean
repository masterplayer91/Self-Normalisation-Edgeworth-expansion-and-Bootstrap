import FourthMarkov
import SixthMomentBudget
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments BootstrapInterpolation

/-- For observations of variance one and cutoff D sqrt n, the sample first
and second moments each obey a fixed-threshold n⁻² tail bound linear in
the sixth moment. -/
theorem coordinate_sixth_deviation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) [NeZero n] (y : Ω → ℝ) (my : Measurable y) {D M δ : ℝ}
    (dp:0<D) (mp:0≤M) (ep:0<δ) (bd:∀ᵐ x ∂μ, |y x|≤D*sqrt n)
    (zero : (∫x,y x ∂μ)=0) (unit : (∫x,y x^2 ∂μ)=1) (six:(∫x,y x^6 ∂μ)≤M) :
    let Q:=Measure.pi (fun _ : Fin n=>μ)
    Q.real {x | δ ≤ |ravg y x|} ≤ (3*(1+M)+1+M)/(δ^4*(n:ℝ)^2) ∧
    Q.real {x | δ ≤ |ravg (fun z=>y z^2-1) x|} ≤
         (D^2*M+1+3*(2+2*M))/(δ^4*(n:ℝ)^2) := by
  intro Q
  let A:=D*sqrt n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have n1:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pi(k:ℕ):Integrable (fun x=>y x^k) μ:=by
    apply (integrable_const (A^k)).mono' (my.pow_const k).aestronglyMeasurable
    filter_upwards [bd] with x hx;rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx k
  let F:=∫x,y x^4 ∂μ
  have fpos:0≤F:=integral_nonneg (fun _=>by positivity)
  have fsq:F^2≤M:=by
    have h:=mixed_square μ y (fun x=>y x^3) (pi 2)
      (by convert pi 4 using 1;funext x;ring)
      (by convert pi 6 using 1;funext x;ring)
    simp_rw [show ∀x,y x*y x^3=y x^4 by intro x;ring,
        show ∀x,(y x^3)^2=y x^6 by intro x;ring,unit,one_mul] at h
    exact h.trans six
  have Fub:F≤1+M:=by nlinarith only [fsq,sq_nonneg (F-1)]
  have v1:(∫ x,y x^2 ∂μ)^2≤1+M:=by rw [unit];linarith
  have f4:(∫ x,y x^4 ∂μ)≤(n:ℝ)*(1+M):=Fub.trans (le_mul_of_one_le_left (by positivity) n1)
  refine ⟨(iid_fourth_deviation μ n y my bd zero v1 f4 ep).trans_eq (by ring),?_⟩
  let g:=fun x=>y x^2-1
  have gm:Measurable g:=(my.pow_const 2).sub_const _
  have gz:(∫x,g x ∂μ)=0:=by dsimp only [g];rw [integral_sub (pi 2) (integrable_const _),unit,integral_const];simp
  have bg:∀ᵐ x ∂μ,|g x|≤A^2+1:=by
    filter_upwards [bd] with x hx
    have z:=pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [sq_abs] at z
    exact (abs_sub ..).trans (by dsimp [A];rw [abs_of_nonneg (sq_nonneg _),abs_one];linarith)
  have ig(k:ℕ):Integrable (fun x=>g x^k) μ:=by
    apply (integrable_const ((A^2+1)^k)).mono' (gm.pow_const k).aestronglyMeasurable
    filter_upwards [bg] with x hx;rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx k
  have m2: (∫x,g x^2 ∂μ)≤F+1:=by
    have i:=integral_mono (ig 2) ((pi 4).add (integrable_const (1:ℝ))) (fun x=>by change (y x^2-1)^2≤y x^4+1;nlinarith only [sq_nonneg (y x)])
    have e:=integral_add (pi 4) (integrable_const (1:ℝ))
    simpa only [Pi.add_apply,integral_const,measureReal_univ_eq_one,one_smul,F] using i.trans_eq e
  have v2:(∫x,g x^2 ∂μ)^2≤2+2*M:=by
    have h:=pow_le_pow_left₀ (integral_nonneg fun x=>sq_nonneg (g x)) m2 2
    nlinarith only [h,fsq,sq_nonneg (F-1)]
  have hi: (∫x,y x^8 ∂μ)≤ D^2*(n:ℝ)*M := by
    have major:∀ᵐ x ∂μ,y x^8≤(D^2*(n:ℝ))*y x^6:=by
      filter_upwards [bd] with x hx
      have z:=pow_le_pow_left₀ (abs_nonneg _) hx 2
      rw [sq_abs,mul_pow,sq_sqrt np.le] at z
      exact (show y x^8=y x^2*y x^6 by ring).le.trans (mul_le_mul_of_nonneg_right z (by positivity))
    have e:=integral_mono_ae (pi 8) ((pi 6).const_mul (D^2*(n:ℝ))) major
    rw [integral_const_mul] at e
    exact e.trans (mul_le_mul_of_nonneg_left six (by positivity))
  have f8(x):g x^4 ≤ y x^8+1 := by
    dsimp only [g]
    by_cases h : 1≤y x^2
    · have b:=pow_le_pow_left₀ (sub_nonneg.mpr h) (by linarith: y x^2-1≤y x^2) 4
      nlinarith only [b]
    · have b:=pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) (by linarith [sq_nonneg (y x)] : 1-y x^2≤1) 4
      nlinarith only [b,pow_nonneg (sq_nonneg (y x)) 4]
  have ig4:(∫x,g x^4 ∂μ)≤(n:ℝ)*(D^2*M+1):=by
    have h:=integral_mono (ig 4) ((pi 8).add (integrable_const (1:ℝ))) f8
    simp only [Pi.add_apply] at h
    rw [integral_add (pi 8) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at h
    nlinarith only [h,hi,n1]
  exact iid_fourth_deviation μ n g gm bg gz v2 ig4 ep
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.coordinate_sixth_deviation
