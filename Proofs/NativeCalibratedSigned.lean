import UniformFittedCorner
import CappedCornerPrice
import NativeSignedState
import ObservedCubicSpecialization
open MeasureTheory Real Set Filter Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification EmpiricalReservoir EmpiricalGaussian EmpiricalCube EmpiricalEndpoint OperatorCylinder
open PolynomialBandShift (Frame)

private theorem extend_spectrum {p:ℕ}{A:M p}{a b c d:ℝ}(s:spectrum A a b)(lo:c≤a)(hi:b≤d):spectrum A c d:=by
  intro x
  have nn:0≤qsize x:=sum_nonneg (fun i _=>sq_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right lo nn).trans (s x).1,(s x).2.trans (mul_le_mul_of_nonneg_right hi nn)⟩

set_option maxHeartbeats 1600000 in
theorem native_calibrated_signed (p:ℕ)(flag:Bool){κ Λ η b ρ U:ℝ}(kp:0<κ)(Lp:0<Λ)
    (ep:0<η)(eu:η≤1/2)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(up:0≤U):
    ∃G C δ:ℝ,0<G ∧ 0<C ∧ 0<δ ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n]{k:ℕ}(P:RowLaw (p+1))
    (F:Frame (p+1) k 3)(X:Vec (p+1)→Vec (p+1))(A₀:M (p+1)){β:ℝ},
    NativeInputs (n:=n) P F X A₀ U b (G*maxFreq n (p+1)) ρ κ Λ β→β≤δ→∀a∈Icc η (1-η),
    let h:=(sqrt (n:ℝ))⁻¹;let μ:Measure (Vec (p+1)):=P;let Q:=populationFace μ X a h
    let B:=correctedScore μ X h Q flag;let y:=fittedCorner flag μ X a h
    |(transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-
       (a+if flag then 0 else h*biasCubic ((correl P,a),parentThird P))|≤C*β:=by
  let K:ℝ:=2+2*((p+1:ℕ):ℝ)
  have k0:0<K:=by dsimp [K];positivity
  obtain ⟨H,hp,states⟩:=native_signed_state p kp Lp ep eu flag
  obtain ⟨W,wp,loc⟩:=loc_budget (p:=p) flag (B:=1) kp Lp ep eu
  obtain ⟨V,vp,spread⟩:=fitted_corner_price_uniform p kp Lp ep eu k0 flag
  let T:=1+W+W*(1+K)+V
  have tp:0≤T:=by dsimp only [T];positivity
  obtain ⟨G,L,k,K₁,gp,lp,ka,kb,law⟩:=corrected_native_score_law (p+1) tp up hp.le bp r0 r1
  let k':=min κ k;let K':=max Λ K₁
  have kp':0<k':=lt_min kp ka;have Kp':0<K':=Lp.trans_le (le_max_left ..)
  obtain ⟨δ,J,dp,jp,gauss⟩:=fitted_gaussian_price_uniform p flag (U:=U) (Z:=1+W) kp' Kp' ep eu k0 wp.le vp.le
  refine ⟨G,L+J,min δ 1,gp,add_pos lp jp,lt_min dp zero_lt_one,?_⟩
  filter_upwards [law] with n laws
  intro _ kF P F X A₀ β nat small a ac h μ Q B y
  haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨rP,aR,thirdP,sc0,fc0,gload⟩:=states n P F X A₀ nat a ac
  let R:=secondRow μ X
  have sc:(R,a)∈spectralClass (p+1) κ Λ η 1:=by
    change (secondRow μ X,a)∈_
    rw [rP];exact sc0
  have sa:spectrum (gram A₀) κ Λ:=nat.spectrum
  have sa':spectrum (gram A₀) k' K':=extend_spectrum sa (min_le_left ..) (le_max_left ..)
  have sp':spectrum (Matrix.of R) k' K':=aR ▸ sa'
  have full:Q∈faceCenters (p+1) k' K' η 1 (1+K) 1:=by
    obtain ⟨⟨⟨h1,h2,h3,h4,h5⟩,h6⟩,h7⟩:=fc0
    exact ⟨⟨⟨h1,h2,h3,h4,extend_spectrum h5 (min_le_left ..) (le_max_left ..)⟩,h6⟩,h7⟩
  let r:=fun z=>1+‖X z‖
  have hm:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
  have rx(z):1≤r z ∧ ‖X z‖≤r z:=⟨(nat.envelope z).1,(nat.envelope z).2.2⟩
  have cap(z):h*r z≤U:=(nat.envelope z).2.1
  have mr:Measurable r:=measurable_const.add nat.measurable.norm
  have be:h^2*(∫w,r w^4 ∂μ)≤β:=nat.fourth
  have b1:β≤1:=small.trans (min_le_right ..)
  let m:=thirdRow μ X;let z:=upperScatterRadius (R,a)
  let s:=∫w,r w^3 ∂μ
  let c:=chosenShift flag ((R,a),m);let v₀:Vec (p+1):=fun _=>h*c
  have yhat:‖y-(fun _=>z)-v₀‖≤V*β:=(spread μ X r nat.measurable mr hm rx cap nat.second nat.centered a sc).trans (mul_le_mul_of_nonneg_left be vp.le)
  have ly:=loc (R,a) sc
  have cm:|c|≤W*‖m‖:=(ly.2 m).1
  obtain ⟨_,spos,_,cs,mcap⟩:=radial_prices μ X r nat.measurable mr hm k0 rx cap nat.second
  have rr:‖R‖≤1:=(le_max_left ‖R‖ ‖a‖).trans sc.1
  obtain ⟨rb,ysize⟩:=fitted_tight_corner m c y hm k0.le wp vp.le rr ly.1 cm mcap spos b1
    (cs.trans (mul_le_mul_of_nonneg_left be k0.le)) yhat
  obtain ⟨A,aa,S₁,emp⟩:=laws P F X A₀ (by decide) nat Q flag gload
  have emp':|(transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-signedCorner A y (h • thirdRow μ B)|≤L*β:=emp y ysize
  have cov:secondRow μ X=gram A₀:=by rw [aR];rfl
  have unit(j):gram A₀ j j=1:=nat.diag j
  have cb:secondRow μ B=gram A:=by rw [aa];rfl
  have sd:spectrum (gram A) k' K':=extend_spectrum S₁ (min_le_right ..) (le_max_right ..)
  have Tbound:‖cubePart (meanFaceCell μ X h)‖≤h*s:=(capped_tensor_price μ X r nat.measurable mr hm k0 rx cap nat.second).1
  have ref:Q=(((gram A₀,a),cubePart (meanFaceCell μ X h)),(0,h)):=by
    rw [←cov];exact population_state X a h nat.centered
  have yc:y=(fun j=>correctedFace flag j (((gram A₀,a),cubePart (meanFaceCell μ X h)),(0,h))):=by
    funext j;change correctedFace flag j Q=_;rw [ref]
  have gy:=gauss μ X r nat.measurable mr hm rx cap nat.second be (small.trans (min_le_left ..)) nat.centered A₀ A cov unit sa' sd a ac
  change R=gram A₀ at cov
  let T₀:=cubePart (meanFaceCell μ X h)
  let q₀:Whole (p+1):=(((gram A₀,a),T₀),(0,h))
  have qeq:q₀=Q:=ref.symm
  let R₀:Entries (p+1):=fun i j=>gram A₀ i j
  have R_eq:R₀=R:=cov.symm
  have bR:‖(R₀,upperScatterRadius (R₀,a))‖≤1+W:=by rw [R_eq];exact rb
  have γ : |chosenShift flag ((R₀,a),m)|≤W*‖m‖:=by rw [R_eq];exact cm
  have tloc:‖(fun j=>correctedFace flag j q₀)-(fun _=>upperScatterRadius (R₀,a))-
      (fun _=>h*chosenShift flag ((R₀,a),m))‖≤V*β:=by rw [←yc,R_eq];exact yhat
  have full₀:q₀∈faceCenters (p+1) k' K' η 1 (1+K) 1:=qeq ▸ full
  have bgram:secondRow μ (correctedScore μ X h q₀ flag)=gram A:=by rw [qeq];exact cb
  have g:=gy bR full₀ Tbound γ tloc bgram
  change |signedCorner A (fun j=>correctedFace flag j q₀) (h • thirdRow μ (correctedScore μ X h q₀ flag))-a-
    (if flag then 0 else h*biasCubic ((gram A₀,a),m))|≤J*β at g
  rw [←yc,qeq,←cov] at g
  change |signedCorner A y (h • thirdRow μ B)-a-(if flag then 0 else h*biasCubic ((R,a),m))|≤J*β at g
  have endeq:R=correl P:=rP
  have meq:m=parentThird P:=thirdP
  rw [←endeq,←meq]
  let v:=if flag then 0 else h*biasCubic ((R,a),m)
  have comb:=abs_add_le ((transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-signedCorner A y (h • thirdRow μ B))
     (signedCorner A y (h • thirdRow μ B)-a-v)
  change |signedCorner A y (h • thirdRow μ B)-a-v|≤J*β at g
  change |(transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-(a+v)|≤_
  have eq:(transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-(a+v)=
    ((transformedLaw (n:=n) μ B).real (lowerEvent (fun _=>false) y)-signedCorner A y (h • thirdRow μ B))+(signedCorner A y (h • thirdRow μ B)-a-v):=by ring
  rw [eq];exact comb.trans ((add_le_add emp' g).trans_eq (add_mul ..).symm)

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.native_calibrated_signed
