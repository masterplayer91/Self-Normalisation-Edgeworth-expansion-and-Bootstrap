import ScalarNormalizer
import LaplaceStrip
open MeasureTheory Real Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.ScalarMarked
open SelfNormalized.CutProjection
def array {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (m:ℕ) := Measure.pi (fun _:Fin m=>μ)
def rowsum {Ω:Type*} (F:Ω→ℝ) {m:ℕ} (x:Fin m→Ω) := ∑ i,F (x i)
private theorem rowsum_meas {Ω:Type*} [MeasurableSpace Ω] {f:Ω→ℝ} (fm:Measurable f) (m:ℕ) :
    Measurable (rowsum (m:=m) f) := Finset.measurable_sum _ fun i _=>fm.comp (measurable_pi_apply i)

/-- Exact product measure after inverting the row likelihood on the two split halves. -/
theorem split_density {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {f:Ω→ℝ} (fm:Measurable f) (a:ℝ) {C:ℝ} (cp:0≤C) (bound:∀x,|a*f x|≤C) (k l:ℕ) (x:ℝ) :
    let θ:=fun y=>a*f y
    let Z:=∫ y,exp (θ y) ∂μ
    let ν:=μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ θ y))
    ((array ν k).prod (array ν l)).withDensity (fun z=>ENNReal.ofReal (exp (-(a*(rowsum f z.1+rowsum f z.2-x)))))=
      ENNReal.ofReal (exp (a*x)/Z^(k+l)) • ((array μ k).prod (array μ l)) := by
  intro θ Z ν
  have tm : Measurable θ := measurable_const.mul fm
  letI : IsProbabilityMeasure ν := (normalized_tilt μ θ tm C cp bound).2.2.2.1
  have mm (m:ℕ) (u:ℝ):Measurable (fun y:Fin m→Ω=>ENNReal.ofReal (exp (u-rowsum θ y))) :=
    (measurable_const.sub (rowsum_meas tm m)).exp.ennreal_ofReal
  have fact (m:ℕ) (u:ℝ) :
    (array ν m).withDensity (fun y=>ENNReal.ofReal (exp (u-rowsum θ y)))=
      (array μ m).withDensity (fun _=>ENNReal.ofReal (exp u/Z^m)) := by
    rw [withDensity_const]; exact IidTilt.restore_density μ θ tm cp bound m u
  have total (m:ℕ) (y:Fin m→Ω) : rowsum θ y = a*rowsum f y := by simp [rowsum,θ,Finset.mul_sum]
  have e:=congrArg₂ Measure.prod (fact k (a*x)) (fact l 0)
  letI : IsProbabilityMeasure (array ν k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array ν l) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array μ l) := Measure.pi.instIsProbabilityMeasure _
  rw [prod_withDensity (mm k (a*x)) (mm l 0),prod_withDensity measurable_const measurable_const] at e
  rw [←withDensity_const]
  convert e using 2
  · funext z
    rw [←ENNReal.ofReal_mul (exp_pos _).le,←exp_add,total,total]
    congr 2;ring
  · funext z
    rw [←ENNReal.ofReal_mul (by positivity),exp_zero,pow_add]
    congr 1;ring

/-- On the original two-block iid experiment, the probability of one selected marked
excursion is bounded by explicit quantities for the tilted opposite block. -/
theorem original_bound {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f g:Ω→ℝ) (fm:Measurable f) (gm:Measurable g) {a K L U:ℝ} (ap:0<a) (up:0≤U) (scale:a*K≤L)
    {C:ℝ} (cp:0≤C) (bound:∀x,|a*f x|≤C) (k l:ℕ) (x b:ℝ) :
    let θ:=fun y=>a*f y
    let Z:=∫ y,exp (θ y) ∂μ
    let ν:=μ.withDensity (fun y=>ENNReal.ofReal (likelihood μ θ y))
    (∀v:ℝ,(array ν l).real {z | v≤rowsum f z ∧ rowsum f z≤v+1/a} ≤ U) →
    ENNReal.ofReal (exp (a*x)/Z^(k+l))*((array μ k).prod (array μ l))
        {z | b≤|rowsum g z.1| ∧ x-K*|rowsum g z.1|≤rowsum f z.1+rowsum f z.2} ≤
      ENNReal.ofReal (((1-exp (-1))⁻¹*U)*exp (-((L-a*K)*b)))*
      ∫⁻ y,ENNReal.ofReal (exp (L*|rowsum g y|)) ∂(array ν k) := by
  intro θ Z ν win
  letI : IsProbabilityMeasure ν := (normalized_tilt μ θ (measurable_const.mul fm) C cp bound).2.2.2.1
  letI : IsProbabilityMeasure (array ν k) := Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure (array ν l) := Measure.pi.instIsProbabilityMeasure _
  have h:=LaplaceStrip.one_marked_half (array ν k) (array ν l) (rowsum f) (rowsum g) (rowsum f)
    (rowsum_meas fm k) (rowsum_meas gm k) (rowsum_meas fm l) ap up scale win x b
  dsimp only at h
  have idn:=split_density μ fm a cp bound k l x
  change ((array ν k).prod (array ν l)).withDensity _ = ENNReal.ofReal (exp (a*x)/Z^(k+l)) • _ at idn
  rw [idn,Measure.smul_apply] at h;exact h
end SelfNormalized.ScalarMarked
end
