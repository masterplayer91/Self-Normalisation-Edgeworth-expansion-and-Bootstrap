import FixedTrialCubeCrossing
import FiniteEmpiricalQuantile
import OrderedEmpiricalLaw
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Specification Experiments EmpiricalGaussian

theorem critical_absolute {p:ℕ}[NeZero p](A:Matrix (Fin p) (Fin p) ℝ)(a:ℝ):
    critical A true a=factorRadius A a:=by
  unfold critical Rank.lowerQuantile factorRadius leftRadius
  congr 1
  ext t
  simp only [mem_setOf_eq]
  unfold diagonalCdf ProjectedSandwich.factorLaw
  rw [map_measureReal_apply (show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop) (test_meas p true t)]
  have e:A.mulVec ⁻¹' testSet true t={z:Vec p|‖A.mulVec z‖≤t}:=by
    ext z;change (∀j,|A.mulVec z j|≤t)↔_
    exact (pi_norm_le_iff_of_nonempty (A.mulVec z)).symm
  rw [e]

/-- Discrete ordinary-bootstrap lower quantile versus the fitted Gaussian
cube radius. Only two evaluations of the *actual* resampling CDF are
needed, at neighboring Gaussian levels. Neither interpolation nor a
conditional density nor a strict/inclusive rank interchange is used. -/
theorem actual_table_radius (p:ℕ){η κ K:ℝ}(ep:0<η)(eu:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1))(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ),
    (∀j,(A*A.transpose) j j=1)→spectrum (A*A.transpose) κ K→
    ∀{a ε:ℝ},a∈Icc η (1-η)→0<ε→a-2*ε∈Icc η (1-η)→a+2*ε∈Icc η (1-η)→
    (∀z∈({a-2*ε,a+2*ε}:Set ℝ),
      let r:=factorRadius A z
      |(Measure.pi (fun _:Fin n=>EmpiricalTube.fitted x)).real {y|maximum .absolute y≤r}-diagonalCdf A true r|≤ε)→
    |cutoff empirical .absolute x a-factorRadius A a|≤C*ε:=by
  obtain ⟨C,cp,crit⟩:=corr_critical p true ep eu kp Kp
  refine ⟨2*C,by positivity,?_⟩
  intro n _ x A diag spec a ε ac en low high fit
  let F:=fun r:ℝ=>empirical x {y|maximum .absolute y≤r}
  let q:=factorRadius A
  have one(z:ℝ)(zc:z∈Icc η (1-η)):
      diagonalCdf A true (q z)=z ∧ |q z-q a|≤C*|z-a|:=by
    have h:=crit A A diag diag spec spec 0 (by norm_num) (by intros;simp) z zc a ac
    simpa only [critical_absolute,add_zero,q] using h
  have emp(z:ℝ)(t:z∈({a-2*ε,a+2*ε}:Set ℝ))(zc:z∈Icc η (1-η)):
      |F (q z)-z|≤ε:=by
    have me:MeasurableSet {y:Rows n (p+1)|maximum .absolute y≤q z}:=measurableSet_le (EmpiricalRankEvents.maximum_measurable _) measurable_const
    change |empirical x _-z|≤ε;rw [EmpiricalTube.fitted_exact x _ me];have h:=fit z t
    change |_-diagonalCdf A true (q z)|≤ε at h;rw [(one z zc).1] at h;exact h
  let L:=q (a-2*ε);let U:=q (a+2*ε)
  have l:F L<a:=by have v:=(abs_le.mp (emp _ (by simp) low)).2;dsimp [L];linarith only [v,en]
  have u:a≤F U:=by have v:=(abs_le.mp (emp _ (by simp) high)).1;dsimp [U];linarith only [v,en]
  have mono:Monotone F:=by
    intro s t st;exact EmpiricalCalibration.freq_mono (fun _ h=>h.trans st)
  have bracket:=Rank.quantile_between F mono l u
  change L≤cutoff empirical .absolute x a ∧ cutoff empirical .absolute x a≤U at bracket
  have qL:= (one _ low).2;have qU:=(one _ high).2
  have diff1: |a-2*ε-a| =2*ε:=by rw [show a-2*ε-a= -(2*ε) by ring,abs_neg,abs_of_pos (by positivity)]
  have diff2:|a+2*ε-a|=2*ε:=by rw [add_sub_cancel_left,abs_of_pos (by positivity)]
  rw [diff1] at qL;rw [diff2] at qU
  rw [abs_le] at qL qU ⊢
  change L-q a≥_ ∧ L-q a≤_ at qL;change U-q a≥_ ∧ U-q a≤_ at qU
  change -(2*C*ε)≤cutoff empirical .absolute x a-q a ∧ _
  constructor <;>linarith only [bracket.1,bracket.2,qL.1,qU.2]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.actual_table_radius
