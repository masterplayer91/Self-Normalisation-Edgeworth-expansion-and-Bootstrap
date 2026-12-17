import PhysicalOmissionPrice
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 600000

/-- The fourth single-row and paired cubic derivatives of the actual fitted
level perturbation at variance-omission z differ from their moments by O(z).
The bound carries physical row powers four and (three,three), respectively. -/
theorem finite_contrast_coefficients {p:ℕ}(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)
    (dg:∀i,(A*A.transpose) i i=1){κ K η a:ℝ}(kp:0<κ)(Kp:0<K)
    (ep:0<η)(al:η<a)(au:a<1-η)(sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qr:ContDiff ℝ 7 q)(r0:ContDiff ℝ 7 k0)(rk:∀c,ContDiff ℝ 7 (fun S=>k S c))
    (rg:∀c d,ContDiff ℝ 7 (fun S=>g S c d))(qp:0<q (A*A.transpose,a))(qc:q (A*A.transpose,a)<C)
    (ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1)):
    let R:Entries (p+1):=A*A.transpose
    let D₁:=fittedContrast 1 R H q a C k0 k g
    let D₂:=fittedContrast 2 R H q a C k0 k g
    ∃B:ℝ,0≤B ∧ ∀ᶠ z:ℝ in 𝓝 0,∀x y s t:Vec (p+1),∀b e:Bool,
      let v:PairRow (p+1):=(chosenRow R x s b,chosenRow R y t e)
      |paramRows 4 0 D₁ (z,v)-lin (k R) (upperMark 4 x b)|≤B * |z| * (rowRadius R x s)^4 ∧
      |paramRows 3 3 D₂ (z,v)-(CubeTensorMoments.bil (g R) (upperMark 3 x b) (upperMark 3 y e)+
        CubeTensorMoments.bil (g R) (upperMark 3 y e) (upperMark 3 x b))| ≤
        B * |z| * (rowRadius R x s)^3*(rowRadius R y t)^3:=by
  intro R D₁ D₂
  have hd:0<Matrix.det H:=by
    have fl:=congrArg Matrix.det iv
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at fl
    apply lt_of_not_ge;intro n
    linarith only [mul_nonpos_of_nonpos_of_nonneg n (mul_self_nonneg A.det),fl]
  obtain ⟨B,hB,one⟩:=compact_contrast_omission 4 0 1 R H dg hd q a C k0 k g
    (qr.of_le (by decide)) (r0.of_le (by decide)) (fun c=>(rk c).of_le (by decide))
    (fun c d=>(rg c d).of_le (by decide)) qp qc
  obtain ⟨D,hD,two⟩:=compact_contrast_omission 3 3 2 R H dg hd q a C k0 k g qr r0 rk rg qp qc
  refine ⟨B+D,add_nonneg hB hD,?_⟩
  filter_upwards [one,two] with z hz₁ hz₂
  intro x y s t b e v
  have zero(j:ℝ):=true_zero_coefficients j A H iv dg kp Kp ep al au sp C q k0 k g qr.continuous
    (fun c=>(rk c).of_le (by decide)) (fun c d=>(rg c d).of_le (by decide)) qp qc ge v
  have b₁:=hz₁ x y s t b e;have b₂:=hz₂ x y s t b e
  dsimp only at b₁ b₂
  change |_ - paramRows 4 0 D₁ (0,v)|≤_ at b₁
  change |_ - paramRows 3 3 D₂ (0,v)|≤_ at b₂
  dsimp only [D₁,D₂] at b₁ b₂
  rw [(zero 1).1,pow_zero,mul_one] at b₁
  rw [(zero 2).2] at b₂
  constructor
  · apply b₁.trans;gcongr;linarith only [hD]
  · apply b₂.trans
    gcongr
    · exact pow_nonneg (zero_le_one.trans (bounded_dilated_choice R y t e).1) 3
    · exact pow_nonneg (zero_le_one.trans (bounded_dilated_choice R x s b).1) 3
    · linarith only [hB]

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.finite_contrast_coefficients
