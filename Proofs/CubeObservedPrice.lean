import CubeGuardedCoverage
import ActualConditionalCube
import GenuineFittedCube
import TrueQuarticCubeModel
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification CubeDensityChart ShiftedInversion EmpiricalReservoir
open PolynomialBandShift (Frame)

theorem full_price_bound {Ω:Type*}{n p:ℕ}(X:Ω→V p)(r:Ω→ℝ)(xr:∀z,‖X z‖≤r z)(z:Fin n→Ω):
    cubePrice (fun i=>X (z i))≤625*fourthWidth (sqrt (n:ℝ))⁻¹ r z:=by
  let h:=(sqrt (n:ℝ))⁻¹
  have hsq:h^2=(n:ℝ)⁻¹:=by dsimp [h];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  have h4:h^4=(n:ℝ)⁻¹*(n:ℝ)⁻¹:=by rw [←hsq];ring
  have sq: (∑i,‖X (z i)‖^4)≤∑i,r (z i)^4:=sum_le_sum (fun i _=>pow_le_pow_left₀ (norm_nonneg _) (xr _) _)
  change _≤625*(h^2+∑i,(h*r (z i))^4)
  simp_rw [mul_pow];rw [←Finset.mul_sum,hsq,h4]
  unfold cubePrice
  nlinarith only [mul_le_mul_of_nonneg_left sq (sq_nonneg (n:ℝ)⁻¹)]

theorem model_large_price {Ω:Type*}[MeasurableSpace Ω]{p q n:ℕ}(μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(F:Frame p q 2){B M U b ρ κ K β H η:ℝ}
    (hp:0<H)(ep:0<η)(z:RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β):
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ)
    P.real {x|η/4≤H*625*fourthWidth h r x}≤(8*H*625/η)*β:=by
  intro h P
  have ir:=model_integrable_fourth μ X r A F z
  obtain ⟨_,pos,iw,ie⟩:=fourthWidth_formula μ n h r z.rm ir
  have hsq:h^2=(n:ℝ)⁻¹:=by dsimp [h];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  have bd:(∫x,fourthWidth h r x ∂P)≤2*β:=by
    rw [ie,hsq];linarith only [z.positive,z.kurtosis]
  have em:(∫x,H*625*fourthWidth h r x ∂P)≤(H*625)*(2*β):=by
    rw [integral_const_mul];exact mul_le_mul_of_nonneg_left bd (by positivity)
  have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=P) (f:=fun x=>H*625*fourthWidth h r x)
    (ae_of_all _ fun x=>mul_nonneg (by positivity) (pos x)) (iw.const_mul _) (η/4)
  have le: P.real {x:Fin n→Ω|η/4≤H*625*fourthWidth h r x}≤(H*625*(2*β))/(η/4):=
    (le_div_iff₀ (by positivity)).2 (by simpa only [mul_comm (η/4)] using mk.trans em)
  exact le.trans_eq (by ring)

theorem canonical_array_ae {p n:ℕ}(Q:RowLaw p)(D:ℝ)
    (cap:∀ᵐx ∂(Q:Measure (Vec p)),‖x‖≤D*sqrt n):
    let μ:Measure (Vec p):=Q;let P:=Measure.pi (fun _:Fin n=>μ)
    (fun x:Rows n p=>fun i=>EmpiricalEndpoint.capRow (D*sqrt n) (x i))=ᵐ[P]id:=by
  intro μ P
  letI:IsProbabilityMeasure μ:=Q.2
  have ae(i:Fin n):∀ᵐx:Rows n p ∂P,‖x i‖≤D*sqrt n:=(EmpiricalMoments.projection_preserves μ i).quasiMeasurePreserving.ae cap
  filter_upwards [ae_all_iff.mpr ae] with x hx
  funext i;exact if_pos (hx i)

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_large_price
