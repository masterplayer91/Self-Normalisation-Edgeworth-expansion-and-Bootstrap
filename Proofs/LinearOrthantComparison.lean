import RawOrthantTransfer
import EmpiricalMatchedRows
open MeasureTheory Set Finset Function Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification BootstrapInterpolation EmpiricalCalibration

/-- For a scaled linear-row experiment, the same compact noise can be
introduced in every Lindeberg step and removed once at the end. This inequality
only uses opposite-sum interval bounds and smoothed leave-one-out derivatives. -/
theorem orthant_lindeberg {p:ℕ} {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (X Z:Ω→Vec p) (mx:Measurable X)(mz:Measurable Z)
    (h:ℝ)(hp:0<h)(n:ℕ)(hn:1≤n)(scale:(n:ℝ)*h^2=1)
    (P G N:Measure (Vec p))[IsProbabilityMeasure P][IsProbabilityMeasure G][IsProbabilityMeasure N]
    (mp:μ.map (fun x=>h • X x)=P)(mg:μ.map (fun x=>h • Z x)=G)
    (match2:MatchedPrimitives μ (linearMarks X Z h))
    (x3:Integrable (fun y=>‖X y‖^3) μ)(z3:Integrable (fun y=>‖Z y‖^3) μ)
    (inoise:Integrable (fun z:Vec p=>‖z‖) N)
    (t:Vec p){L δ b H:ℝ}(bp:0≤b)(H0:0≤H)
    (strips:∀Q,(Q=P ∨ Q=G)→∀j x w,0≤w→
      (sums Q n).real {z:Vec p|abs (z j-x)≤w}≤L*w+δ)
    (cont:let f:=step N (indicatorTest (lowerBox t) (lowerBox_meas t))
      ∀j,j+1≤n→∃S:Test (Vec p),
        (∀y,|(mixed P G (n-1) j f).value y-S.value y|≤b*h^3) ∧
        ContDiff ℝ 3 S.value ∧ ∀l≤3,∀y,‖iteratedFDeriv ℝ l S.value y‖≤H) :
    |cdf (sums P n) t-cdf (sums G n) t|≤
      (2*b+H*((∫y,‖X y‖^3 ∂μ)+(∫y,‖Z y‖^3 ∂μ)))*h+
        2*p*(L*(∫z:Vec p,‖z‖ ∂N)+δ) := by
  classical
  let f:=indicatorTest (lowerBox t) (lowerBox_meas t)
  let a(Q:Measure (Vec p))[IsProbabilityMeasure Q]:=(step N (step (sums Q n) f)).value 0
  have cut (Q:Measure (Vec p))[IsProbabilityMeasure Q](hQ:Q=P ∨ Q=G):
      |cdf (sums Q n) t-a Q|≤p*(L*(∫z:Vec p,‖z‖ ∂N)+δ):=
    remove_common_noise (sums Q n) N t inoise (strips Q hQ)
  have A:=cut P (by simp)
  have B:=cut G (by simp)
  have C:=linear_lindeberg_rate μ X Z mx mz h hp n hn scale P G mp mg match2 x3 z3
    (step N f) 0 bp H0 cont
  rw [show (∫z:Fin n→Vec p,(step N f).value (0+∑i,z i) ∂Measure.pi (fun _=>P))=a P from smooth_product_cdf P N n t,
      show (∫z:Fin n→Vec p,(step N f).value (0+∑i,z i) ∂Measure.pi (fun _=>G))=a G from smooth_product_cdf G N n t] at C
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp A).1,(abs_le.mp C).1,(abs_le.mp B).2],
    by linarith only [(abs_le.mp A).2,(abs_le.mp C).2,(abs_le.mp B).1]⟩

private theorem basis_expand {p:ℕ}(h:ℝ)(x:Vec p):
    ∑i:Fin p,(x i) • (Pi.single i h :Vec p)=h • x := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · simp [mul_comm]
  · intro k _ hkj;simp [Pi.single_eq_of_ne (Ne.symm hkj)]
  · simp

/-- Genuine correlated rows and empirical parent rows can be supplied by
matched_centered_generator. This identity turns its primitive hypothesis into
the exact linear comparison consumed above, using only first and second moments. -/
theorem linear_matching {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    {p:ℕ}(X Z:Ω→Vec p)(h:ℝ)
    (xi:∀i,Integrable (fun w=>X w i) μ)(zi:∀i,Integrable (fun w=>Z w i) μ)
    (xx:∀i j,Integrable (fun w=>X w i*X w j) μ)(zz:∀i j,Integrable (fun w=>Z w i*Z w j) μ)
    (same1:∀i,(∫w,X w i ∂μ)=∫w,Z w i ∂μ)(same2:∀i j,(∫w,X w i*X w j ∂μ)=∫w,Z w i*Z w j ∂μ):
    MatchedPrimitives μ (linearMarks X Z h) := by
  let U:=fun i:Fin p=>(Pi.single i h:Vec p)
  let S:=fun _:Fin p=>fun _:Fin p=>(0:Vec p)
  let H:=fun _:Bool=>fun _:Ω=>(0:Vec p)
  have a:=matched_lifted_pair μ X Z U S H xi zi xx zz same1 same2
  have eq:liftedPair μ X Z U S H=linearMarks X Z h:=by
    unfold liftedPair linearMarks
    congr 1
    · funext b y;cases b <;> simp [U,basis_expand]
    · funext b y;cases b <;> simp [S]
  rw [←eq];exact a
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.orthant_lindeberg
