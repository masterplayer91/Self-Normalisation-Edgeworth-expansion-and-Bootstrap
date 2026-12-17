import CubeGuardedCrossing
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion
open PolynomialBandShift (Frame)

theorem model_scatter_compact {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)
    (X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β η a:ℝ}
    (ep:0<η)(ac:a∈Icc η (1-η))(model:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β):
    ((fun i j=>A i j,fun i j=>(A*A.transpose) i j,a):Model p)∈scatterClass p 1 κ K η (max 1 U):=by
  have aj(i j:Fin p):‖A i j‖≤1:=by
    have dj:=model.diag i
    change (∑k,A i k*A i k)=1 at dj
    have ej:A i j*A i j≤1:=dj ▸ single_le_sum (s:=Finset.univ) (fun k _=>mul_self_nonneg (A i k)) (mem_univ j)
    rw [Real.norm_eq_abs,abs_le];constructor <;> nlinarith only [ej,sq_nonneg (A i j+1),sq_nonneg (A i j-1)]
  have normA:‖(fun i j=>A i j:Entries p)‖≤1:=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun i=>(pi_norm_le_iff_of_nonneg zero_le_one).2 (aj i))
  refine ⟨?_,ac.1,ac.2,(fun j=>(model.diag j).ge),?_,model.spectrum⟩
  · change ‖((fun i j=>A i j,fun i j=>(A*A.transpose) i j,a):Model p)‖≤_
    simp only [Prod.norm_def,max_le_iff]
    have aa:‖a‖≤1:=by rw [Real.norm_eq_abs,abs_of_pos (ep.trans_le ac.1)];linarith only [ac.2,ep]
    exact ⟨normA.trans (le_max_left ..),model.entries.trans (le_max_right ..),aa.trans (le_max_left ..)⟩
  · intro i j;change (A*A.transpose) i j*(sqrt ((A*A.transpose) i i)*sqrt ((A*A.transpose) j j))=_
    rw [model.diag,model.diag,sqrt_one,mul_one,mul_one]

/-- A same-sample Gaussian scatter approximation to all the fitted cut
faces, outside a single exceptional event of order β, is enough for the
two-sided actual coverage bound of order β. -/
theorem guarded_cube_coverage (p:ℕ){κ K η B M U b ρ D:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V (p+1))(r:Ω→ℝ)(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){q:ℕ}(F:Frame (p+1) q 2){β a:ℝ},
    a∈Icc η (1-η)→RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    ∀(G:(Fin n→Ω)→V (p+1))(Z:Set (Fin n→Ω)),Measurable G→(∀x j,0≤G x j)→P.real Z≤D*β→
    (∀x,x∉Z→∀j,|G x j-fittedGaussianFace j (fullScatter h X x,fullMean h X x,a)|≤D*fourthWidth h r x)→
    |P.real {x|∀j,|trialNumerator h X x j|≤G x j}-a|≤C*β:=by
  choose C pos cross using fun j:Fin (p+1)=>guarded_scalar_crossing p (B₀:=max 1 U) (B:=B) (M:=M) (U:=U)
      zero_lt_one kp Kp ep bp r0 r1 dp j
  choose δ H _ Hpos jet using fun j:Fin (p+1)=>fitted_gaussian_face_taylor p (B:=max 1 U) zero_lt_one kp Kp ep j
  let D₁:=∑j,C j
  let H₁:=∑j,H j
  have DD:0≤D₁:=sum_nonneg (fun j _=>(pos j).le)
  have HH:0≤H₁:=sum_nonneg (fun j _=>Hpos j)
  obtain ⟨V,vp,fe⟩:=model_fitted_cube (p+1) (K:=K) Bp mp up HH DD bp r0 r1 kp
  refine ⟨V,vp,?_⟩
  filter_upwards [Filter.eventually_all.2 cross,fe] with n ce fe
  intro Ω _ μ _ X r A q F β a ac model h P G Z gm gn zb ok
  let s:Model (p+1):=(fun i j=>A i j,fun i j=>(A*A.transpose) i j,a)
  have hs:=model_scatter_compact μ X r A F ep ac model
  have gr(j:Fin (p+1)):‖faceGrad s j‖≤H₁:=
    ((jet j s hs).1).trans (single_le_sum (fun j _=>Hpos j) (mem_univ j))
  have w(j:Fin (p+1))(sg:ℝ)(su:|sg|=1):P.real ({x|G x j<sg*trialNumerator h X x j} ∆
      fittedAffineFace h (factorRadius A a) X (A*A.transpose) (faceGrad s) j sg)≤D₁*β:=by
    have z:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans model.positive
    exact (ce j μ X r A F model hs G Z zb (fun x nx=>ok x nx j) sg su).trans
      (mul_le_mul_of_nonneg_right (single_le_sum (fun j _=>(pos j).le) (mem_univ j)) z)
  have qr:=gaussian_cube_level A model.diag ep (ep.trans_le ac.1) ac.2
  have rad:=fe μ X r A F model (factorRadius A a) (faceGrad s) G qr.2.1 gr gm gn w
  rwa [←radius_is_diagonal,qr.2.2.2] at rad
end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.guarded_cube_coverage
