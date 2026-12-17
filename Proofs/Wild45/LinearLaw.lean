import Wild45.Interpolation
import Wild45.Identify
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

open Finset
def varianceSum (a : Fin n → ℝ) := ∑ i, a i ^ 2
def thirdSum (a : Fin n → ℝ) := ∑ i, |a i| ^ 3

theorem gaussian_projection (a : Fin n → ℝ) :
    (gaussianColumn n).map (dot a) = N01.map (fun z => √(varianceSum a)*z) := by
  have m : Measurable (dot a) := by unfold dot;fun_prop
  have q : Measurable (fun z => √(varianceSum a)*z) := by fun_prop
  refine Measure.ext_of_charFun ?_
  funext t
  have p (c : ℝ) : phi N01 (fun z => c*z) = Complex.exp (-(c:ℂ)^2/2) := by
    have h := charFun_gaussianReal (μ:=0) (v:=1) c
    rw [charFun_apply_real] at h
    simpa [phi,N01,neg_div] using h
  have tr (d : ℝ) : phi N01 (fun z => t*(d*z)) =
      Complex.exp ((-(t:ℂ)^2/2) * d^2) := by
    simp_rw [←mul_assoc,p];push_cast;ring_nf
  have r := independent_phases (fun _ : Fin n => N01) (fun i z => t*(a i*z))
  simp_rw [←mul_sum,tr] at r
  rw [←Complex.exp_sum,←mul_sum] at r
  have e := tr (√(varianceSum a))
  rw [←Complex.ofReal_pow (√(varianceSum a)),Real.sq_sqrt (show 0 ≤ varianceSum a by unfold varianceSum;positivity)] at e
  simp only [varianceSum,Complex.ofReal_sum,Complex.ofReal_pow] at e
  rw [charFun_apply_real, charFun_apply_real,integral_map m.aemeasurable
    (by fun_prop : Measurable (fun z:ℝ => Complex.exp (t*(z:ℂ)*Complex.I))).aestronglyMeasurable,
     integral_map q.aemeasurable
    (by fun_prop : Measurable (fun z:ℝ => Complex.exp (t*(z:ℂ)*Complex.I))).aestronglyMeasurable]
  simpa only [dot,phi,Complex.ofReal_mul] using r.trans e.symm

def avgΦ (μ : Measure ℝ) (b h : ℝ) := ∫ z, Φ (h*(b-z)) ∂μ

theorem avgΦ_compare (m : Weight ν) (a : Fin n → ℝ) (t h : ℝ) :
    |avgΦ ((sample ν n).map (dot a)) t h -
      (∫ z, Φ (h*(t-√(varianceSum a)*z)) ∂N01)| ≤
    factor ν * (|-h|^3 * thirdSum a) := by
  let g := fun z => Φ (h*(t-z))
  have gm : Measurable g := phi_cont.measurable.comp (by fun_prop)
  have m1 : Measurable (dot a) := by unfold dot;fun_prop
  have m2 : Measurable (fun z => √(varianceSum a)*z) := by fun_prop
  have r := test_compare m (fun j => (-h)*a j) (h*t)
  have eq (w) : h*t+dot (fun j => (-h)*a j) w = h*(t-dot a w) := by
    unfold dot
    simp_rw [mul_assoc,←mul_sum]
    ring
  have sm : ∑ i, |(-h)*a i|^3 = |-h|^3*thirdSum a := by
    simp [thirdSum,abs_mul,mul_pow,mul_sum]
  simp_rw [eq] at r
  rw [sm] at r
  have v : (∫ w, g (dot a w) ∂gaussianColumn n) =
      ∫ z, g (√(varianceSum a)*z) ∂N01 := by
    rw [←integral_map m1.aemeasurable gm.aestronglyMeasurable, gaussian_projection,
      integral_map m2.aemeasurable gm.aestronglyMeasurable]
  change |(∫ z,g z ∂(sample ν n).map (dot a)) - (∫ z,g (√(varianceSum a)*z) ∂N01)| ≤ _
  rw [←v,integral_map m1.aemeasurable gm.aestronglyMeasurable]
  exact r

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
theorem smooth_limit (m : Weight ν) {k : ι → ℕ} (a : ∀ i, Fin (k i) → ℝ)
    (v : Tendsto (fun i => varianceSum (a i)) l (𝓝 1))
    (d : Tendsto (fun i => thirdSum (a i)) l (𝓝 0)) (t h : ℝ) :
    Tendsto (fun i => avgΦ ((sample ν (k i)).map (dot (a i))) t h) l (𝓝 (avgΦ N01 t h)) := by
  have b : Tendsto (fun i => ∫ z, Φ (h*(t-√(varianceSum (a i))*z)) ∂N01) l
      (𝓝 (avgΦ N01 t h)) := by
    unfold avgΦ
    refine tendsto_integral_filter_of_norm_le_const ?_ ⟨1,?_⟩ ?_
    · exact Eventually.of_forall fun i => (phi_cont.comp (by fun_prop)).aestronglyMeasurable
    · exact Eventually.of_forall (fun i => ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (phi01 _).1]; exact (phi01 _).2)
    · apply ae_of_all
      intro z
      have j := (phi_cont.comp (show Continuous (fun u : ℝ => h*(t-√u*z)) by fun_prop)).tendsto 1
      simpa [Function.comp_def] using j.comp v
  have r := (d.const_mul (|-h|^3)).const_mul (factor ν)
  simp only [mul_zero] at r
  have w := b.sub r
  have u := b.add r
  rw [sub_zero] at w;rw [add_zero] at u
  have s := tendsto_of_tendsto_of_tendsto_of_le_of_le w u
    (f:=fun i => avgΦ ((sample ν (k i)).map (dot (a i))) t h)
    (fun i => by dsimp;linarith [(abs_le.mp (avgΦ_compare m (a i) t h)).1])
    (fun i => by dsimp;linarith [(abs_le.mp (avgΦ_compare m (a i) t h)).2])
  simpa using s

end Wild45
