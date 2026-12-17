import PackedQuarticRows
import ShellScatter
import TwoSixthFitWindows
open MeasureTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Specification Experiments EmpiricalPrice EmpiricalCube Cramer TrueBoundedComponent
open EmpiricalFrequency EmpiricalTwoBands PolynomialBandShift CubeDensityChart

/-- The pure linear frequencies of the quartic window already give a
uniform lower spectral bound for an empirical parent, independently of its
realized sixth moment. Unit variances give the upper bound p. -/
theorem quartic_window_spectrum {p k:ℕ}[NeZero p](F:Frame p k 4)(P:RowLaw p){b R ρ:ℝ}
    (bp:0<b)(br:b≤R)(r1:ρ<1)(std:standardRows P)(band:localBand F P b R ρ):
    spectralBounds P (2*(1-ρ)/(b^2*(p:ℝ))) p:=by
  let μ:Measure (Vec p):=P
  letI:IsProbabilityMeasure μ:=P.2
  let Y:=id (α:=Vec p)
  let enc:=fun (u:Vec p) (i:Fin k)=>∑j,if packedLin F j=i then u j else 0
  have lab(u:Vec p)(j:Fin p):enc u (packedLin F j)=u j:=by simp [enc,(packed_injective F).eq_iff]
  have miss(u:Vec p)(i:Fin k)(ne:∀j,packedLin F j≠i):enc u i=0:=by simp [enc,ne]
  have len(u:Vec p):‖enc u‖=‖u‖:=by
    apply le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).2 ?_) ((pi_norm_le_iff_of_nonneg (norm_nonneg (enc u))).2 ?_)
    · intro i;by_cases used:∃j,packedLin F j=i
      · obtain ⟨j,rfl⟩:=used;rw [lab];exact norm_le_pi_norm u j
      · push_neg at used;rw [miss _ _ used,norm_zero];exact norm_nonneg _
    · intro j;rw [←lab u j];exact norm_le_pi_norm _ _
  have iden(u:Vec p)(x:Vec p):(∑i,enc u i*features F i x)=linLoad Y u x:=by
    simp only [enc,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm]
    unfold linLoad;apply sum_congr rfl;intro j _
    simp [packed_linear,Y]
  have sh:∀u:Vec p,‖u‖=b→‖phi μ (linLoad Y u)‖≤ρ:=by
    intro u hu;have t:=band (enc u) ⟨by rw [len,hu],by rwa [len,hu]⟩
    convert t using 2
    apply integral_congr_ae;apply ae_of_all;intro x
    simp only [TrueBoundedComponent.phase,liftedPhase,iden]
  have sq(j:Fin p):MemLp (fun x:Vec p=>Y x j) 2 μ:=by
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply j).aestronglyMeasurable).2
    simpa only [Y,id_eq,Real.rpow_two,sq_abs] using (variance_one_budget P std j).1
  have sb(j:Fin p):(∫x,(Y x j)^2 ∂μ)≤1:=by simpa only [Y,id_eq,pow_two] using (std j).2.le
  intro v
  have z:=shell_scatter_bounds μ Y measurable_id sq bp r1 sb sh v
  simpa only [physicalGram,Y,id_eq,μ,correl,rowEnergy,GaussianOrthant.bil,mul_assoc,mul_one] using z
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.quartic_window_spectrum
