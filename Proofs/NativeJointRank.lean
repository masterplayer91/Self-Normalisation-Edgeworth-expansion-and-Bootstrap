import PhysicalRankSource
import JointRankCoverage
open MeasureTheory Real Finset Set Filter
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification Experiments EmpiricalCube EmpiricalGaussian EmpiricalEndpoint EmpiricalReservoir
open PolynomialBandShift (Frame)

theorem native_joint_rank (p:ℕ){κ K η B b ρ D:ℝ}
    (kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D)(flag:Bool):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{q d:ℕ}(P:RowLaw (p+1))(F:Frame (p+1) q d)
    (X:Vec (p+1)→Vec (p+1))(A:Matrix (Fin (p+1)) (Fin (p+1)) ℝ){β:ℝ},
    3≤d→NativeInputs (n:=n) P F X A B b (2*maxFreq n (p+1)) ρ κ K β→
    ∀a∈Icc η (1-η),
    let μ:Measure (Vec (p+1)):=P
    let pr:=Measure.pi (fun _:Fin n=>μ);let h:=(sqrt (n:ℝ))⁻¹;let r:=fun y=>1+‖X y‖
    ∀(G:(Fin n→Vec (p+1))→Vec (p+1))(Z:Set (Fin n→Vec (p+1))),pr.real Z≤D*β→
    (∀x,x∉Z→∀j,|G x j-correctedFace flag j (fullFaceState h X a x)|≤D*fourthWidth h r x)→
    |pr.real {w|∀j,h*(∑i,X (w i) j)≤G w j}-pr.real {w|∀j,h*(∑i,fittedScore flag μ X a h (w i) j)≤fittedCorner flag μ X a h j}|≤C*β:=by
  let M:ℝ:=2+2*((p+1:ℕ):ℝ)
  have Mp:0≤M:=by dsimp only [M];positivity
  obtain ⟨C,cp,joint⟩:=joint_rank_transfer p (B:=1) (W:=1+M) (H:=1) (b:=2*b) (ρ:=(1+ρ)/2)
    kp Kp ep eu (by positivity) (by linarith only [r0]) (by linarith only [r1]) dp flag
  have src:=physical_rank_source p (B:=B) (b:=b) kp Kp ep eu r1 Mp flag
  refine ⟨C,cp,?_⟩
  filter_upwards [joint,src,eventually_ge_atTop (1:ℕ)] with n je se n1
  intro k d P F X A β dh nat a ha μ pr h r
  haveI:IsProbabilityMeasure μ:=P.2
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have nr:Measurable r:=measurable_const.add nat.measurable.norm
  have ir4:Integrable (fun y=>r y^4) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^4)).mono' (nr.pow_const _).aestronglyMeasurable
    apply ae_of_all;intro y
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    apply pow_le_pow_left₀ (zero_le_one.trans (nat.envelope y).1)
    apply (le_div_iff₀ hp).2;change r y*h≤B;rw [mul_comm];exact (nat.envelope y).2.1
  have eq:Matrix.of (secondRow μ X)=A*A.transpose:=by ext i j;exact nat.gram i j
  have spec:spectrum (Matrix.of (secondRow μ X)) κ K:=by rw [eq];exact nat.spectrum
  obtain ⟨qc,freq⟩:=se μ X r F (a:=a) dh nat.measurable nr nat.envelope nat.second nat.centered
    (fun j=>(nat.gram j j).trans (nat.diag j)) spec ha nat.window
  have hi:(n:ℝ)^2≤maxFreq n (p+1):=by
    unfold maxFreq
    rw [←rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by exact_mod_cast n1)
    push_cast;linarith [Nat.cast_nonneg (α:=ℝ) p]
  have realfreq(j:Fin (p+1))(t:ℝ)(lo:2*b≤|t|)(up:|t|≤(n:ℝ)^2):
      ‖Cramer.phi μ (fun y=>t*fittedScore flag μ X a h y j)‖≤(1+ρ)/2:=
    freq j t lo ((up.trans hi).trans_eq (by ring))
  have hb:h^2≤β:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le];exact nat.beta
  exact je μ X nat.measurable a β ir4 hb nat.fourth qc realfreq
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_joint_rank
