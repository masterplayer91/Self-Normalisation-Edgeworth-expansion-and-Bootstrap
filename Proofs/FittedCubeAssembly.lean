import GeneralFittedIndices
import AbsoluteCubeEvent
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators symmDiff
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification ShiftedInversion
open PolynomialBandShift (Frame)
open ProjectedSandwich (factorLaw event)

set_option maxHeartbeats 2000000 in
/-- Given the scalar fitted-vs-affine crossing bounds for the real data-dependent thresholds, signed finite-band comparison plus finite inclusion-exclusion proves their joint cube coverage, allowing arbitrary dependence among thresholds and numerators. -/
theorem model_fitted_cube (p:ℕ)[NeZero p]{B M U b ρ κ K H₀ D:ℝ}
    (Bp:0≤B)(mp:0≤M)(up:0≤U)(hp:0≤H₀)(dp:0≤D)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V p)(r:Ω→ℝ)(A:Matrix (Fin p) (Fin p) ℝ){q:ℕ}(F:Frame p q 2){β:ℝ},
    RawTrialModel (n:=n) μ X r A F B M U b ρ κ K β→∀(t:ℝ)(L:Fin p→FaceSpace p→L[ℝ]ℝ)(G:(Fin n→Ω)→V p),
    let h:=(sqrt (n:ℝ))⁻¹;let P:=Measure.pi (fun _:Fin n=>μ);let U₀:=trialNumerator (n:=n) h X
    0≤t→(∀j,‖L j‖≤H₀)→Measurable G→(∀x j,0≤G x j)→
    (∀(j:Fin p)(sg:ℝ), |sg|=1→ P.real ({x|G x j<sg*U₀ x j} ∆ fittedAffineFace h t X (A*A.transpose) L j sg)≤D*β)→
    |P.real {x|∀j,|U₀ x j|≤G x j}-EmpiricalGaussian.diagonalCdf A true t|≤C*β:=by
  classical
  have cpJ(J:Finset (Fin p)):Fintype.card J≤p:=by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (Subtype.val:J→Fin p) Subtype.val_injective
  choose C pos est using fun J:Finset (Fin p)=>model_fitted_indices p (Fintype.card J) (cpJ J) Bp mp up hp bp r0 r1 (K:=K) κp
  let H:=(p:ℝ)*D+∑J:Finset (Fin p),C J
  let N:=(∑i∈Finset.range (p+1),∑J∈(Finset.univ:Finset (Fin p)).powersetCard i,(Fintype.card (J→Bool):ℝ))
  have Hn:0≤H:=add_nonneg (mul_nonneg (Nat.cast_nonneg p) dp) (sum_nonneg (fun j _=>(pos j).le))
  have Nn:0≤N:=sum_nonneg (fun i _=>sum_nonneg (fun j _=>Nat.cast_nonneg _))
  refine ⟨1+N*H,add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg Nn Hn),?_⟩
  filter_upwards [Filter.eventually_all.2 est,eventually_ge_atTop (1:ℕ)] with n all n1
  intro Ω _ μ _ X r A q F β model t L G h P U₀ tn lb mg gp ce
  let μ₀:=factorLaw A
  let T₀:V p→V p:=fun _ _=>t
  have b0:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans model.positive
  have posh:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast (show 0<n by omega)))
  have me:=array_trial_meas (n:=n) X model.xm h t
  let nr:=fun (J:Finset (Fin p))(e:J→Bool)=>P.real (signHit U₀ G J e)
  let af:=fun (J:Finset (Fin p))(e:J→Bool)=>P.real (fittedAffineSet h t X (A*A.transpose) L (sel J) (signs J e))
  let gr:=fun (J:Finset (Fin p))(e:J→Bool)=>μ₀.real (signHit id T₀ J e)
  have nat(J:Finset (Fin p))(e:J→Bool):|nr J e-af J e|≤(p:ℝ)*D*β:=by
    change |P.real _-P.real _|≤_
    rw [signHit_reindex]
    apply (conjunction_cost P
      (fun i:Fin (Fintype.card J)=>{x|G x (sel J i)<signs J e i*U₀ x (sel J i)})
      (fun i:Fin (Fintype.card J)=>fittedAffineFace h t X (A*A.transpose) L (sel J i) (signs J e i))
      (fun i=>ce (sel J i) _ (sign_abs _))).trans
    have c:(Fintype.card J:ℝ)≤p:=by exact_mod_cast cpJ J
    rw [Fintype.card_fin];nlinarith only [mul_le_mul_of_nonneg_right c (mul_nonneg dp b0)]
  have affine(J:Finset (Fin p))(e:J→Bool):|(af J e+af J (flipSign e))/2-gr J e|≤C J*β:=by
    have a:=all J μ X r A F model L (sel J) (signs J e) t lb (fun _=>sign_abs _) tn
    have fl:signs J (flipSign e)= -(signs J e):=funext (signs_flip J e)
    dsimp only [af,gr];rw [fl,gaussian_hit_reindex];exact a
  have one(J:Finset (Fin p))(e:J→Bool):|(nr J e+nr J (flipSign e))/2-gr J e|≤H*β:=by
    have n₁:=abs_le.mp (nat J e);have n₂:=abs_le.mp (nat J (flipSign e));have g:=abs_le.mp (affine J e)
    have low: C J≤∑J:Finset (Fin p),C J:=single_le_sum (fun j _=>(pos j).le) (mem_univ J)
    have h':=(mul_le_mul_of_nonneg_right low b0)
    dsimp [H];rw [abs_le];constructor <;>linarith only [n₁.1,n₁.2,n₂.1,n₂.2,g.1,g.2,h']
  have paired(J:Finset (Fin p))(e:J→Bool):
      |(nr J e+nr J (flipSign e))/2-(gr J e+gr J (flipSign e))/2|≤H*β:=by
    have f:=one J e;have g:=one J (flipSign e);rw [flip_twice] at g
    exact paired_abs_transfer _ _ _ _ _ _ f g (by simp)
  have main:=fitted_cube_synthesis P μ₀ U₀ G id T₀ me.1 mg measurable_id measurable_const
    gp (fun _ _=>tn) (mul_nonneg Hn b0) paired
  rw [←cube_gaussian_level];apply main.trans
  change N*(H*β)≤(1+N*H)*β
  linarith only [b0]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.model_fitted_cube
