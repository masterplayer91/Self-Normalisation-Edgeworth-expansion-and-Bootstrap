import OrdinaryCoverage
import OrderedEmpiricalLaw
import EmpiricalGaussianCritical
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Specification Experiments EmpiricalGaussian EmpiricalOrdinary EmpiricalTube EmpiricalRankEvents EmpiricalCalibration

/-- The uniform deterministic Gaussian comparison is evaluated on the empirical
row law itself. This theorem produces the lower/upper exact quantile brackets,
including ties, with the covariance-dependent Gaussian critical value specified. -/
theorem empirical_parent_bracket (p:ℕ){η κ K:ℝ}(ep:0<η)(eb:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀{n:ℕ}[NeZero n](x:Rows n (p+1))(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ)
      (dA:∀i,(A*A.transpose) i i=1)(reg:spectrum (A*A.transpose) κ K)
      {a e:ℝ}(ee:0<e)(lo:η≤a-2*e)(hi:a+2*e≤1-η),
      (∀z∈Icc η (1-η),
        |(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤critical A false z}-
          diagonalCdf A false (critical A false z)|≤e)→
      empirical x {y|maximum .upper y≤critical A false a-C*e}<a ∧
      a≤empirical x {y|maximum .upper y≤critical A false a+C*e}:=by
  obtain ⟨L,L0,W⟩:=corr_critical p false ep eb kp Kp
  refine ⟨2*L,by positivity,?_⟩
  intro n inst x A dA reg a e ee lo hi cdf
  let I:=Icc η (1-η)
  have aI:a∈I:=⟨by linarith,by linarith⟩
  have lI:a-2*e∈I:=⟨lo,by linarith⟩
  have hI:a+2*e∈I:=⟨by linarith,hi⟩
  have comp(z)(zin):=W A A dA dA reg reg 0 (by norm_num) (fun _ _=>by simp) z zin a aI
  have ga(z)(hz:z∈I):|(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤critical A false z}-z|≤e:=by
    simpa only [(comp z hz).1] using cdf z hz
  have wl:= (comp _ lI).2;have wh:=(comp _ hI).2
  simp only [add_zero,sub_sub_cancel_left,abs_neg,add_sub_cancel_left,abs_of_pos (show 0<2*e by positivity)] at wl wh
  let c₀:=critical A false a;let cl:=critical A false (a-2*e);let ch:=critical A false (a+2*e)
  have below:c₀-2*L*e≤cl:=by dsimp only [c₀,cl];linarith only [(abs_le.mp wl).1]
  have above:ch≤c₀+2*L*e:=by dsimp only [c₀,ch];linarith only [(abs_le.mp wh).2]
  have ms(t:ℝ):MeasurableSet {y:Rows n (p+1)|maximum .upper y≤t}:=
    measurableSet_le (maximum_measurable _) measurable_const
  rw [fitted_exact x _ (ms _),fitted_exact x _ (ms _)]
  constructor
  · have prob: (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤c₀-2*L*e} ≤
        (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤cl}:=
      measureReal_mono (fun y hy=>le_trans hy below)
    apply prob.trans_lt;change (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤critical A false (a-2*e)}<a
    linarith only [(abs_le.mp (ga _ lI)).2,ee]
  · have prob: (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤ch} ≤
        (Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤c₀+2*L*e}:=
      measureReal_mono (fun y hy=>le_trans hy above)
    apply le_trans _ prob;change a≤(Measure.pi (fun _:Fin n=>fitted x)).real {y|maximum .upper y≤critical A false (a+2*e)}
    linarith only [(abs_le.mp (ga _ hI)).1,ee]

end SelfNormalized.OrdinaryCLT
