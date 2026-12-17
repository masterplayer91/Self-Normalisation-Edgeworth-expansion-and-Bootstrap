import GenuineLoads
import CapProduct
import SampleNormalizer
section
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments

private theorem scale_plateau {n b A E c:ℝ} (hn:0<n) (hb:0<b) (he:0≤E)
    (hc:0≤c) (ca:2*c≤A) (cb:2*c*b^2 ≤ A) :
    2*c*min E n ≤ n*A*min 1 (n⁻¹*E/b^2) := by
  have positive : 0<n*b^2 := by positivity
  by_cases small : n⁻¹*E/b^2≤1
  · rw [min_eq_right small]
    have h0:=mul_le_mul_of_nonneg_left (min_le_left E n) (by positivity:0≤2*c)
    have ee:=mul_le_mul_of_nonneg_right cb he
    apply h0.trans
    calc
      2*c*E≤A*E/b^2 := (le_div_iff₀ (sq_pos_of_pos hb)).mpr (by nlinarith only [ee])
      _=n*A*(n⁻¹*E/b^2):= by field_simp [ne_of_gt hn,ne_of_gt hb];ring
  · rw [min_eq_left (le_of_not_ge small),mul_one]
    exact (mul_le_mul_of_nonneg_left (min_le_right E n) (by positivity)).trans
      (by simpa [mul_comm] using mul_le_mul_of_nonneg_right ca hn.le)

/-- Both physical sampling envelopes are consequences of the one-row
normalizer and scalar cap geometry. This includes the plateau beyond √n and
arbitrary frequencies in the marks with the original signed coordinate load. -/
theorem sampling_envelope_bands {p n k:ℕ} (P:RowLaw p) (hn:0<n) (I:Finset (Fin p))
    (j:Fin k→Fin p) (inj:Function.Injective j) (mem:∀i,j i∈I) (sgn a ξ t:Vec k)
    (sg:∀i,sgn i*sgn i=1) (Q:Fin k→Fin p→ℝ) (τ d K b ρ D c Z:ℝ)
    (hb:0<b) (hD:0≤D) (hc:0≤c) (hK:0≤K) (hZ:0≤Z)
    (ca:2*c≤(1-ρ^2)/8) (cb:2*c*b^2≤(1-ρ^2)/8) :
    let N:=loadingN j sgn (sqrt n)⁻¹
    let V:=affineLoads Q t
    let q0:=10*K*d^2
    let E:=∑i,(ξ i)^2
    let H:=2*capCost^k
    let U:=sampleCapEnvelope P n I N V t a ξ τ d K b ρ
    ((∫y,exp (cutPhase I τ (arraySource a N) (arraySource a V) y) ∂(P:Measure _))^n≤2*Z) →
    (∀i,|a i| * |t i| *q0≤1) → (∀i,|t i| *q0≤1) → (∀i,|t i| *q0*D≤1) →
    (E≤D^2 → U ≤ Z*H*exp (-(2*c)*min E n)) ∧
      U ≤ Z*H*(1+E)^k*exp (-c*min E n) := by
  intro N V q0 E H U mgf realT capT ps
  have en:0≤E:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr hn
  have qnn:0≤q0:=by dsimp [q0];positivity
  have capnn : 0≤ capCost := by unfold capCost;positivity
  have damp:=signed_load_energy I j inj mem sgn ξ sg (sqrt n)⁻¹
  have norm : (∑l∈I,(arraySource ξ N l)^2)=(n:ℝ)⁻¹*E := by
    simpa only [N,inv_pow,Real.sq_sqrt nn.le] using damp
  let rate:=(1-ρ^2)/8
  let raw:=exp (-(n:ℝ)*rate*min 1 ((∑l∈I,(arraySource ξ N l)^2)/b^2))
  have re : raw ≤ exp (-(2*c)*min E n) := by
    unfold raw;rw [norm];apply exp_le_exp.mpr
    have e:=scale_plateau nn hb en hc ca cb
    dsimp only [rate]
    linarith only [e]
  let θ:=fun i=> -contour a ξ i*(t i:ℂ)
  let prod:=∏i, capFactor (θ i) q0
  let row:= (∫y,exp (cutPhase I τ (arraySource a N) (arraySource a V) y) ∂(P:Measure _))^n
  have ueq : U=row*raw*prod:=by
    simp only [U,row,raw,prod,sampleCapEnvelope,capFactor,rate,θ,q0,mul_assoc,neg_mul]
  have re0:0≤raw:=(exp_pos _).le
  have prod0:0≤prod:=Finset.prod_nonneg fun i _=>by unfold capFactor; positivity
  have both:=cap_product_gain a ξ t qnn realT capT ps hD
  have mz:=mul_le_mul mgf re re0 (mul_nonneg (by norm_num) hZ)
  rw [ueq]
  refine ⟨fun inside=>?_,?_⟩
  · have r:=mul_le_mul mz (both.1 inside) prod0 (by positivity)
    apply r.trans_eq;dsimp [H];ring
  · have r:=mul_le_mul mz both.2 prod0 (by positivity)
    have mono:exp (-(2*c)*min E n)≤exp (-c*min E n):=by
      apply exp_le_exp.mpr
      nlinarith [mul_nonneg hc (le_min en nn.le)]
    apply r.trans
    calc
      _=(Z*H*(1+E)^k)*exp (-(2*c)*min E n):=by dsimp [H];ring
      _≤_:=mul_le_mul_of_nonneg_left mono (by dsimp [H];positivity)
end SelfNormalized.CutProjection
end
end
