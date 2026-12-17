import CubeMeasuredFaces
import QuarticCoverageReduction
open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open Experiments Specification EmpiricalRankEvents EmpiricalReservoir EmpiricalEndpoint
open EmpiricalMoments CubeDensityChart ShiftedInversion PolynomialBandShift

set_option maxHeartbeats 1800000 in
/-- Ordinary empirical two-sided coverage for bounded standardized populations
in the triangular-array reduction.  Only the stated row assumptions appear
in this theorem, including in the data-dependent critical value. -/
theorem bounded_abs_empirical_endpoint (p:ℕ){η M κ K b ρ D:ℝ}
    (ep:0<η)(el:η≤1/2)(mp:0≤M)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0<D):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](Q:RowLaw (p+1)),standardRows Q→momentBound Q 4 M→spectralBounds Q κ K→
      liftGap Q 2 b ρ→(∀ᵐx ∂(Q:Measure (Vec (p+1))),‖x‖≤D*sqrt n)→
      ∀a∈Icc η (1-η),|coverage Q (rule (n:=n) .directAbsolute η) a-a|≤C/(n:ℝ):=by
  classical
  obtain ⟨q,⟨F⟩⟩:=frame_exists (p+1) 2
  let T:=sqrt (((p+1:ℕ):ℝ)/(η/2))
  obtain ⟨Λ,E,H,Λp,Ep,Hp,conditional⟩:=genuine_fitted_cube_cdf (Λ:=K) F mp bp r0 r1 kp (show 0≤T from sqrt_nonneg _)
  obtain ⟨J,Jp,cut⟩:=conditional_cube_cdf_cutoff p ep el (half_pos kp) (add_pos Kp (half_pos kp))
  let ZC:=E+8*H*625/η
  let wC:=J*H*625
  let C₀:=ZC+wC
  have Z0:0≤ZC:=by dsimp only [ZC];positivity
  have w0:0≤wC:=by dsimp only [wC];positivity
  have c0:0≤C₀:=add_nonneg Z0 w0
  obtain ⟨V,Vp,physical⟩:=guarded_cube_coverage p kp Kp ep (by positivity:(0:ℝ)≤1+D)
    (by positivity:(0:ℝ)≤2+2*((p+1:ℕ):ℝ)) zero_le_one bp r0 r1 c0
  have both:=conditional.and physical
  obtain ⟨N,large⟩:=eventually_atTop.1 both
  let C:=1+(N:ℝ)+V*8*(1+((p+1:ℕ):ℝ)*M)
  refine ⟨C,by dsimp only [C];positivity,?_⟩
  intro n inst Q std mom spec gap cap a ac
  let μ:Measure (Vec (p+1)):=Q
  let P:=Measure.pi (fun _:Fin n=>μ)
  letI:IsProbabilityMeasure μ:=Q.2
  letI:IsProbabilityMeasure P:=Measure.pi.instIsProbabilityMeasure _
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have ap:0<a:=ep.trans_le ac.1
  have a1:a≤1:=by linarith only [ep,ac.2]
  by_cases nN:N≤n
  swap
  · have ev:0≤coverage Q (rule (n:=n) .directAbsolute η) a ∧ coverage Q (rule (n:=n) .directAbsolute η) a≤1:=
      ⟨measureReal_nonneg,measureReal_le_one⟩
    have one:|coverage Q (rule (n:=n) .directAbsolute η) a-a|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    apply one.trans;rw [le_div_iff₀ np,one_mul]
    have lt:(n:ℝ)≤N:=by exact_mod_cast le_of_lt (lt_of_not_ge nN)
    have w:0≤V*8*(1+((p+1:ℕ):ℝ)*M):=by positivity
    dsimp only [C];linarith
  obtain ⟨fit,outer⟩:=large n nN
  let h:=(sqrt (n:ℝ))⁻¹;have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hsq:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  let X:=capRow (p:=p+1) (D*sqrt n);let r:=fun x=>1+‖X x‖
  let data:=fun z:Rows n (p+1)=>fun i=>X (z i)
  obtain ⟨A,β,_,_,βb,_,model⟩:=true_quartic_model Q dp.le kp bp.le F std mom spec gap cap
  change RawTrialModel (n:=n) μ X r A F (1+D) (2+2*((p+1:ℕ):ℝ)) 1 b ρ κ K β at model
  have win(t)(ht:t∈band b (Λ*maxFreq n (p+1))):‖∫z,TrueBoundedComponent.phase F t z ∂μ‖≤ρ:=
    EmpiricalTube.liftGap_frame F Q bp.le gap t ht.1
  obtain ⟨Z,zb,good⟩:=fit Q std mom spec win
  let B₁:={z:Rows n (p+1)|η/4≤H*625*fourthWidth h r z}
  let bad:=data ⁻¹' Z ∪ B₁
  have ae:data=ᵐ[P]id:=canonical_array_ae Q D cap
  have pb:P.real (data ⁻¹' Z)=P.real Z:=by
    apply measureReal_congr;filter_upwards [ae] with z az;change (data z∈Z)=(z∈Z);rw [az];rfl
  have β0:0≤β:=(inv_nonneg.mpr np.le).trans model.positive
  have bB:P.real bad≤C₀*β:=by
    have orig:P.real (data ⁻¹' Z)≤E*β:=by
      rw [pb];exact zb.trans (by rw [div_eq_mul_inv];exact mul_le_mul_of_nonneg_left model.positive Ep.le)
    have price:P.real B₁≤(8*H*625/η)*β:=model_large_price μ X r A F Hp ep model
    apply (measureReal_union_le ..).trans ((add_le_add orig price).trans _)
    change E*β+(8*H*625/η)*β≤((E+8*H*625/η)+wC)*β
    nlinarith only [mul_nonneg w0 β0]
  let G:=fun z:Rows n (p+1)=>fun j=>cutoff empirical .absolute (data z) a*sqrt (sampleRawGram (data z) j j)
  have Gm:Measurable G:=measured_data_faces X model.xm ap a1
  have Gp(z:Rows n (p+1))(j):0≤G z j:=mul_nonneg (absolute_cutoff_nonnegative _ ap a1) (sqrt_nonneg _)
  have raw(z:Rows n (p+1)):fullScatter h X z=sampleRawGram (data z):=by
    funext i j;change h^2*_=(n:ℝ)⁻¹*_;rw [hsq]
  have mean(z:Rows n (p+1)):fullMean h X z=fittedMean (data z):=by
    funext j;unfold fullMean fittedMean;rw [hsq];simp [data,Finset.sum_apply,smul_eq_mul]
  have err(z:Rows n (p+1))(ez:z∉bad)(j:Fin (p+1)):
      |G z j-fittedGaussianFace j (fullScatter h X z,fullMean h X z,a)|≤C₀*fourthWidth h r z:=by
    have w:=good (data z) (fun hz=>ez (Or.inl hz))
    have lower:H*cubePrice (data z)≤H*625*fourthWidth h r z:=by
      rw [mul_assoc];apply mul_le_mul_of_nonneg_left _ Hp.le
      exact full_price_bound X r (fun z=>(model.envelope z).2.2) z
    have small:H*cubePrice (data z)≤η/4:=lower.trans (le_of_lt (lt_of_not_ge (fun hz=>ez (Or.inr hz))))
    have pp:0<cubePrice (data z):=by unfold cubePrice;positivity
    have g:=cut (data z) w.2.1 (fun j=>(w.2.2.1 j).1) w.1 w.2.2.2.1 (mul_pos Hp pp) small w.2.2.2.2 a ac j
    rw [raw,mean];apply g.trans
    have W0:0≤fourthWidth h r z:=by unfold fourthWidth;positivity
    have z₁:=mul_le_mul_of_nonneg_left lower Jp.le
    change J*(H*cubePrice (data z))≤(ZC+J*H*625)*fourthWidth h r z
    nlinarith only [z₁,mul_nonneg Z0 W0]
  have rawres:=outer μ X r A F ac model G bad Gm Gp bB err
  have eqv(z:Rows n (p+1)):
      (∀j,|trialNumerator h X z j|≤G z j)↔empiricalSingle .absolute (data z) a:=by
    change _↔maximum .absolute (data z)≤cutoff empirical .absolute (data z) a
    rw [absolute_event_raw X hp (absolute_cutoff_nonnegative _ ap a1) z]
    apply forall_congr';intro j
    change _≤_*sqrt ((n:ℝ)⁻¹*∑i,X (z i) j*X (z i) j)↔_≤_*sqrt (h^2*∑i,(X (z i) j)^2)
    simp only [hsq,pow_two]
  have law:P.real {z|∀j,|trialNumerator h X z j|≤G z j}=coverage Q (rule (n:=n) .directAbsolute η) a:=by
    apply measureReal_congr
    filter_upwards [ae] with z az
    change (∀j,|trialNumerator h X z j|≤G z j)=(empiricalSingle .absolute z a)
    apply propext;simpa only [az,id_eq] using eqv z
  rw [law] at rawres
  apply rawres.trans ((mul_le_mul_of_nonneg_left βb Vp.le).trans _)
  rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ np.le
  dsimp only [C];nlinarith only [Nat.cast_nonneg (α:=ℝ) N]

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.bounded_abs_empirical_endpoint
