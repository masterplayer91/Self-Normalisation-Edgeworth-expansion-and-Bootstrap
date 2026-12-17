import Theorem43SingleRotation

/-!
# Ordinary single wild bootstrap for the absolute maximum

Namespace OrdinaryWildThreeHalves.TwoSided. The bootstrap uses the
sample-centered columns and recomputes their denominators. The observed
maximum and the multiplier quantile use the same data.

Write D = 1 + log n + log p, r = D^(3/2) / sqrt n.

* removed gives an expected O(r²) cost for all the omitted coordinates.
* band controls all central radii by the same two half-sample bounds with
  ordinary and tilted means O(r), outside a set of probability O(r).
* inverse gives the central inverse modulus for the Gaussian cube.
* decision bounds disagreement with the Gaussian decision by C r.
  No projected characteristic function gap is needed for these results.
* coverage bounds the uniform coverage error by C r for every n,p
  under the data assumptions of the paper. consistent treats log p = o(n^(1/3)).
* single combines this first-order bound and the earlier Gaussian limit.

The unrestricted second-order bound in Theorem43Single is not asserted.
-/

/-! ## 1. Removing smoothing with weights 2 to the size of the intersection -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

theorem oriented_total_jitter_remainder {n p:ℕ} [NeZero n] [NeZero p] (b:ℕ→ℝ) (bp:∀k,0<b k) :
    (∑J:Finset (Fin p),(2:ℝ)^J.card*((J.card:ℝ)*2*
      exp (-(blockJitterWidth (b J.card) n p J.card)^2/(8*b J.card)))) ≤ 2*exp 2/(n:ℝ)^8 := by
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have p1:1≤(p:ℝ):=by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have term (k:ℕ) : (2:ℝ)^k*((k:ℝ)*2*exp (-(blockJitterWidth (b k) n p k)^2/(8*b k)))
      ≤ (2/(n:ℝ)^8)*(2*(p:ℝ)⁻¹)^k := by
    have b8:0<8*b k:=mul_pos (by norm_num) (bp k)
    have v : 0≤8*log (n:ℝ)+(k:ℝ)*log (2*(p:ℝ)) := by
      have a:=log_natCast_nonneg n; have z:=log_nonneg (show 1≤2*(p:ℝ) by linarith); positivity
    have id:-(blockJitterWidth (b k) n p k)^2/(8*b k) = -(8*log (n:ℝ)+(k:ℝ)*log (2*(p:ℝ))) := by
      unfold blockJitterWidth; rw [sq_sqrt (mul_nonneg b8.le v)]; field_simp; ring
    have kn : (k:ℝ)≤(2:ℝ)^k := by
      clear id v b8
      induction k with
      | zero => norm_num
      | succ k ih =>
        rw [Nat.cast_succ,pow_succ]; linarith only [ih,one_le_pow₀ (show (1:ℝ)≤2 by norm_num) (n:=k)]
    have nk : exp (8*log (n:ℝ))=(n:ℝ)^8 := by
      rw [show (8:ℝ)=(↑(8:ℕ):ℝ) from rfl,Real.exp_nat_mul,exp_log np]
    rw [id,Real.exp_neg,Real.exp_add,nk,Real.exp_nat_mul,Real.exp_log (mul_pos (by norm_num) pp),mul_pow]
    simp only [mul_pow]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kn (by norm_num : (0:ℝ)≤2)) (by positivity)) (by positivity)).trans_eq
    field_simp; ring
  have sumId : (∑J:Finset (Fin p),(2*(p:ℝ)⁻¹)^J.card) = (1+2*(p:ℝ)⁻¹)^p := by
    simpa using (Finset.prod_one_add (f:=fun _:Fin p=>2*(p:ℝ)⁻¹) univ).symm
  have h:(1+2*(p:ℝ)⁻¹)^p≤exp 2 := by
    have a:=pow_le_pow_left₀ (by positivity : 0≤1+2*(p:ℝ)⁻¹)
      ((add_comm ..).le.trans (Real.add_one_le_exp (2*(p:ℝ)⁻¹))) p
    rwa [←Real.exp_nat_mul,mul_left_comm (p:ℝ) (2:ℝ),mul_inv_cancel₀ pp.ne',mul_one] at a
  apply (sum_le_sum (s:=univ) (fun J _=>term J.card)).trans
  rw [←mul_sum,sumId]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by ring)

theorem oriented_desmoothed_retained_sum {n p:ℕ} [NeZero n] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K η s B C:ℝ} (data:dataClass P M κ K) (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cent:gaussianMaxCDF A s∈Icc η (1-η))
    (Cn:0≤C) (bn:0≤B) (ru:rate n p≤1)
    (small:4*(supJitterConstant C B*sqrt (rate n p))≤1)
    (budget:32*gaussianShiftConstant C B κ K η*uniformOrderConstant*sqrt (rate n p)≤1)
    (lo mid top h:ℝ) (x:Rows n p):
    let S:=univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤truncOrder (rate n p))
    let E:=fun (J:Finset (Fin p))=>retainedBlockSet (coreIndex J) lo mid top h
    let w:=fun (J:Finset (Fin p))=>blockJitterWidth (retJitter C B n p J.card) n p J.card
    let F:=fun (J:Finset (Fin p))=>(E J).indicator (fun y=>
      max (rawFittedSmoothedError Cn bn ν J mid y (s-w J)) (rawFittedSmoothedError Cn bn ν J mid y (s+w J))) x
    let H:=fun (J:Finset (Fin p))=>(E J).indicator (fun y=>
      max (rawGaussianCoreSmoothedError Cn bn A J mid y (s-w J)) (rawGaussianCoreSmoothedError Cn bn A J mid y (s+w J))) x
    (∑J∈S,(2:ℝ)^J.card*(E J).indicator (fun y=>rawUnsmoothedError ν A J y s) x)≤
      (∑J∈S,(2:ℝ)^J.card*F J)+(∑J∈S,(2:ℝ)^J.card*H J)+
      4*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))*rate n p+4*exp 2/(n:ℝ)^8:=by
  intro S E w F H
  let r:=rate n p
  let G:=gaussianShiftConstant C B κ K η
  let v:=fun (J:Finset (Fin p))=>(1+(J.card:ℝ))^4*upperIntersection A J s
  let T:=fun (J:Finset (Fin p))=>(J.card:ℝ)*2*exp (-(w J)^2/(8*retJitter C B n p J.card))
  let D:=fun (J:Finset (Fin p))=>(E J).indicator (fun y=>rawUnsmoothedError ν A J y s) x
  have rn:0≤r:=by dsimp only [r];rw [rate_sqrt_form];have d0:=zero_le_one.trans (logSize_ge_one n p);positivity
  have Gn:0≤G:=by dsimp only [G,gaussianShiftConstant,gaussianSaddleCap];positivity
  have vm(J):0≤v J:=mul_nonneg (by positivity) measureReal_nonneg
  have tm(J):0≤T J:=by dsimp only [T];positivity
  have one(J:Finset (Fin p))(hJ:J∈S):D J≤F J+H J+(4*G*r)*v J+2*T J:=by
    have jk:= (Finset.mem_filter.mp hJ).2
    by_cases ok:x∈E J
    · dsimp only [D,F,H];rw [Set.indicator_of_mem ok,Set.indicator_of_mem ok,Set.indicator_of_mem ok]
      let k:=J.card
      let b:=retJitter C B n p k
      let d:=w J
      let j:=coreIndex J
      let V:=centeredDesign j x
      let Q:=alignedCore mid j x
      let R:=populationFactorRows A J
      have bp:0<b:=(ret_jitter_high_frequency (n:=n) (p:=p) (k:=k) Cn bn).1
      have dp:0≤d:=sqrt_nonneg _
      have u₁:=block_threshold_shift P A data fac kp Kp ep eu cent Cn bn ru J jk.1 jk.2 small budget
        (u:= -(2*d)) (by rw [abs_neg,abs_of_nonneg (show 0≤2*d by positivity)])
      have u₂:=block_threshold_shift P A data fac kp Kp ep eu cent Cn bn ru J jk.1 jk.2 small budget
        (u:=2*d) (abs_of_nonneg (show 0≤2*d by positivity)).le
      rw [←sub_eq_add_neg] at u₁
      have gcap:max |upperIntersection A J (s-2*d)-upperIntersection A J s|
           |upperIntersection A J (s+2*d)-upperIntersection A J s|≤4*G*r*v J:=by
        exact (max_le u₁ u₂).trans_eq (by dsimp only [v,G,r];ring)
      have lm {q:ℕ}(V:Rows q k):Measurable (linearVector V):=by unfold linearVector;fun_prop
      have z:=double_jitter_sandwich (c:=2*b) (sample ν n) (sample stdGaussian p) (mul_pos (by norm_num) bp) dp
        (linearVector V) (linearVector R) (lm _) (lm _) s
      let f:=fun t=>sampleSmoothedOrthant (2*b) (mul_pos (by norm_num) bp) (sample ν n) (linearVector V) (flatCut t)
      let g:=fun t=>sampleSmoothedOrthant (2*b) (mul_pos (by norm_num) bp) (sample stdGaussian p) (linearVector R) (flatCut t)
      let X:=fun t=>rawFittedSmoothedError Cn bn ν J mid x t
      let Y:=fun t=>rawGaussianCoreSmoothedError Cn bn A J mid x t
      have fg(t):|f t-g t|≤X t+Y t:=
        abs_sub_le (f t) (sampleSmoothedOrthant (2*b) (mul_pos (by norm_num) bp) (sample stdGaussian n) (linearVector Q) (flatCut t)) (g t)
      have pair:max |f (s-d)-g (s-d)| |f (s+d)-g (s+d)|≤max (X (s-d)) (X (s+d))+max (Y (s-d)) (Y (s+d)):=
        max_le ((fg _).trans (add_le_add (le_max_left ..) (le_max_left ..))) ((fg _).trans (add_le_add (le_max_right ..) (le_max_right ..)))
      dsimp only [R] at z
      simp only [population_factor_orthant (A:=A) (J:=J)] at z
      have qeq: (4:ℝ)*(2*b)=8*b:=by ring
      change rawUnsmoothedError ν A J x s≤max (X _) (X _)+max (Y _) (Y _)+_+_
      apply z.trans
      change max |f (s-d)-g (s-d)| |f (s+d)-g (s+d)|+_+2*((k:ℝ)*2*exp (-d^2/(4*(2*b))))≤_
      rw [qeq]
      exact add_le_add_right (add_le_add pair gcap) _
    · dsimp only [D,F,H];rw [Set.indicator_of_not_mem ok,Set.indicator_of_not_mem ok,Set.indicator_of_not_mem ok]
      have en:=vm J;have et:=tm J;positivity
  have wt (J)(hj:J∈S):(2:ℝ)^J.card*D J≤(2:ℝ)^J.card*F J+(2:ℝ)^J.card*H J+(4*G*r)*((2:ℝ)^J.card*v J)+2*((2:ℝ)^J.card*T J):=by
    exact (mul_le_mul_of_nonneg_left (one J hj) (by positivity : (0:ℝ)≤2^J.card)).trans_eq (by ring)
  have vbd:(∑J∈S,(2:ℝ)^J.card*v J)≤exp (((33:ℝ)^K-1)*(-log η)):=by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun J _ _=>mul_nonneg (by positivity) (vm J))).trans
    have z:=polynomial_intersection_sum P A data fac Kp (z:=2) (by norm_num) ep cent.1 4
    simpa only [v,←mul_assoc,show (1:ℝ)+2*2^4=33 by norm_num] using z
  have tb:(∑J∈S,(2:ℝ)^J.card*T J)≤2*exp 2/(n:ℝ)^8:=by
    apply (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun J _ _=>mul_nonneg (by positivity) (tm J))).trans
    exact oriented_total_jitter_remainder (fun k=>retJitter C B n p k) (fun k=>(ret_jitter_high_frequency (n:=n) (p:=p) (k:=k) Cn bn).1)
  apply (Finset.sum_le_sum (s:=S) wt).trans
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  have u:=mul_le_mul_of_nonneg_left vbd (show 0≤4*G*r by positivity)
  have z:=mul_le_mul_of_nonneg_left tb (show 0≤(2:ℝ) by norm_num)
  apply (add_le_add (add_le_add_left u _) z).trans_eq
  dsimp only [r,G];ring

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 2. Weighted Fourier inversion on retained intersections -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

theorem oriented_indexed_fitted_fourier_two_half_widths {i l p:ℕ} [NeZero (i+l)] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B L a c V η C γ:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c) (vn:0≤V) (ℓ:Fin p) (ru:rate (i+l) p≤1)
    (Cn:0≤C) (γp:0<γ) (tilt:|a|≤V*sqrt (logSize (i+l) p)/sqrt ((i+l:ℕ):ℝ))
    (lo h:ℝ)
    (u v:Finset (Fin p)→Rows (i+l) p→ℝ)
    (cent:∀J x,gaussianMaxCDF A (u J x)∈Icc η (1-η) ∧ gaussianMaxCDF A (v J x)∈Icc η (1-η)):
    let n:=i+l; let D:=logSize n p; let r:=rate n p; let m:=truncOrder r
    let q:=sqrt D/sqrt n; let mid:=c*sqrt n/((m:ℝ)*sqrt D); let top:=c*sqrt n/sqrt D
    let dc:=exp (2*L)*|a|+M/mid^3+(exp (2*L)+3)*q+top/(n:ℝ)
    let U:=saddleEnergyConstant η κ
    let H₀:=(c+centerBandConstant M L c V*uniformOrderConstant)*sqrt U
    let d:=fourierBandConstant C B γ U; let base:=orthantGeometryBase κ K*fourierBandBase γ
    let S:=Finset.univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤m)
    let W:=fun {h:ℕ}=>summableHalfWidth (n:=n) (h:=h) P A B c η 0 (H₀^2/2) (B*H₀) (16*base)
    ∀(x₁:Rows i p)(x₂:Rows l p),let x:=Fin.append x₁ x₂
    x∉centeredBandFailure C B γ mid top lo h dc U D m →
        (∑J∈S,(2:ℝ)^J.card*(retainedBlockSet (coreIndex J) lo mid top h).indicator (fun y=>
          max (rawFittedSmoothedError Cn bn ν J mid y (u J y))
              (rawFittedSmoothedError Cn bn ν J mid y (v J y))) x)≤(2*r*d)*(W x₁+W x₂):=by
  intro n D r m q mid top dc U H₀ d base S W x₁ x₂ x ok
  let R:=fun (J:Finset (Fin p))(e:Fin J.card→Fin 3)(x:Rows n p)=>
    pairedSaddleProduct P ν (coreIndex J) e lo mid top h (u J) (v J) x
  let E:=fun (J:Finset (Fin p))(x:Rows n p)=>
    D*sqrt D*alignedCubic B (0+B*H₀*J.card) (H₀^2/2+B*H₀*J.card) mid (coreIndex J) x+
    D*alignedRowMismatch mid (coreIndex J) x
  let G:=fun (J:Finset (Fin p))(x:Rows n p)=>max (upperIntersection A J (u J x)) (upperIntersection A J (v J x))
  let Z:=fun (J:Finset (Fin p))(x:Rows n p)=>∑e:Fin J.card→Fin 3,
    G J x*(base^J.card*(1+(J.card:ℝ))^3*(R J e x*E J x+r*R J e x))
  let Y:=fun x=>∑J∈S,(2:ℝ)^J.card*Z J x
  have un:0≤U:=by dsimp only [U,saddleEnergyConstant];positivity
  have mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (f:=fun x=>(x ℓ)^4) (fun x=>by positivity)).trans (data.1 ℓ).2.2.2
  have h0:0≤H₀:=by dsimp only [H₀,centerBandConstant,uniformOrderConstant];positivity
  have dn:0≤d:=by dsimp only [d,fourierBandConstant,fourierPolyBase,fourierDamp];positivity
  have b0:0≤base:=by dsimp only [base,orthantGeometryBase,fourierBandBase];positivity
  have d0:0≤D:=zero_le_one.trans (logSize_ge_one n p)
  have n0:0≤(n:ℝ):=Nat.cast_nonneg _
  have m0:0≤(m:ℝ):=Nat.cast_nonneg _
  have mid0:0≤mid:=by dsimp only [mid];positivity
  have top0:0≤top:=by dsimp only [top];positivity
  have dc0:0≤dc:=by dsimp only [dc,q];positivity
  let err:=fun (J:Finset (Fin p))=>(retainedBlockSet (coreIndex J) lo mid top h).indicator (fun y=>
        max (rawFittedSmoothedError Cn bn ν J mid y (u J y)) (rawFittedSmoothedError Cn bn ν J mid y (v J y))) x
  have major:(∑J∈S,(2:ℝ)^J.card*err J)≤d*Y x:=by
    rw [show d*Y x=∑J∈S,d*((2:ℝ)^J.card*Z J x) by dsimp only [Y];rw [Finset.mul_sum]]
    apply Finset.sum_le_sum;intro J hj
    have hJ:1≤J.card ∧ J.card≤m:=(Finset.mem_filter.mp hj).2
    rw [mul_left_comm d]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    dsimp only [err]
    by_cases ret:x∈retainedBlockSet (coreIndex J) lo mid top h
    · rw [Set.indicator_of_mem ret]
      have lc:=ret_uniform_band_tilt_caps (κ:=γ) (L:=L) mn cp vn Cn bn un hJ.1 hJ.2 ru tilt
      have lb: (retBand n J.card C B γ top mid dc (sqrt U*(J.card:ℝ)*sqrt D)).L≤0+B*H₀*J.card:=by
        apply lc.1.trans_eq;dsimp only [H₀];ring
      have lc':(retBand n J.card C B γ top mid dc (sqrt U*(J.card:ℝ)*sqrt D)).Lc≤H₀^2/2+B*H₀*J.card:=by
        apply lc.2.trans;apply le_add_of_nonneg_right;positivity
      have point(t:ℝ)(co:gaussianMaxCDF A t≤1-η)(pick:t=u J x ∨ t=v J x):
          rawFittedSmoothedError Cn bn ν J mid x t≤d*Z J x:=
        actual_smoothed_fit_gap P ν A data wgt fac kp Kp ep eu bn Cn γp J hJ.1 hJ.2 ru x lo mid top h dc _ _ (u J) (v J) t co pick
          (add_nonneg top0 dc0) (add_nonneg mid0 dc0) ret lb lc' ok
      exact max_le (point _ (cent J x).1.2 (Or.inl rfl)) (point _ (cent J x).2.2 (Or.inr rfl))
    · rw [Set.indicator_of_not_mem ret]
      suffices eq:Z J x=0 by rw [eq,mul_zero]
      have zr(e):R J e x=0:=Set.indicator_of_not_mem ret _
      simp only [Z,zr,zero_mul,mul_zero,add_zero,Finset.sum_const_zero]
  apply major.trans
  let qG:=quantile (gaussianMaxCDF A) η
  let cutG:=gaussianSaddleCap η*sqrt D
  let mH:=fun {h:ℕ}(J:Finset (Fin p))(e:Fin J.card→Fin 3)(w:Rows h p)=>
    actualMarkHalf (n:=n) (coreIndex J) (faceDirection e) (saddleUnitAnchor P (coreIndex J) cutG)
       (blockPopulation P (coreIndex J)) B mid top (0+B*H₀*J.card) (H₀^2/2+B*H₀*J.card) w
  let cost:=fun {h:ℕ}(J:Finset (Fin p))(e:Fin J.card→Fin 3)(w:Rows h p)=>
    upperIntersection A J qG*((16*base)^J.card*mH J e w)
  have Qcent:=gaussian_central_threshold A ep eu
  have ga(J):G J x≤upperIntersection A J qG:=
    max_le (upperIntersection_antitone A J (Qcent.2 _ (cent J x).1.1)) (upperIntersection_antitone A J (Qcent.2 _ (cent J x).2.1))
  have rn:0≤r:=by change 0≤D^((3:ℝ)/2)/sqrt n;positivity
  have zface(J:Finset (Fin p))(hj:J∈S)(e:Fin J.card→Fin 3):
     (2:ℝ)^J.card*(G J x*(base^J.card*(1+(J.card:ℝ))^3*(R J e x*E J x+r*R J e x)))≤2*r*(cost J e x₁+cost J e x₂):=by
    let k:=J.card
    have size1:1≤k:=(Finset.mem_filter.mp hj).2.1
    have qq:=actual_saddle_joint_half_face P ν A data wgt fac ep eu bn b0 size1 (coreIndex J) e lo mid top h
      (0+B*H₀*J.card) (H₀^2/2+B*H₀*J.card) mid0 top0 (u J) (v J) (fun y=>⟨(cent J y).1.2,(cent J y).2.2⟩) x₁ x₂
    have pos {j:ℕ}(w:Rows j p):0≤mH J e w:=by
      dsimp only [mH,actualMarkHalf];apply mul_nonneg (exp_nonneg _)
      apply Finset.sum_nonneg;intro _ _;apply Finset.sum_nonneg;intro _ _
      dsimp only [splitMarkWidth,halfFourth,alignedCubicFactor];positivity
    have g0:0≤G J x:=(show 0≤upperIntersection A J (u J x) from measureReal_nonneg).trans (le_max_left ..)
    have xs:=pos x₁;have ys:=pos x₂
    have nQ:0≤2*r*((8*base)^k*mH J e x₁+(8*base)^k*mH J e x₂):=by positivity
    apply (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left qq g0).trans
      (mul_le_mul_of_nonneg_right (ga J) nQ)) (by positivity : (0:ℝ)≤2^J.card)).trans_eq
    dsimp only [cost,k];rw [show (16:ℝ)*base=2*(8*base) by ring,mul_pow (2:ℝ)];ring
  have zz:Y x≤2*r*(W x₁+W x₂):=by
    dsimp only [Y,Z];simp only [Finset.mul_sum]
    apply (Finset.sum_le_sum (s:=S) (fun J hj=>Finset.sum_le_sum (s:=Finset.univ) (fun e _=>zface J hj e))).trans_eq
    change (∑J∈S,∑e:Fin J.card→Fin 3,2*r*(cost J e x₁+cost J e x₂))=
       2*r*((∑J∈S,∑e:Fin J.card→Fin 3,cost J e x₁)+(∑J∈S,∑e:Fin J.card→Fin 3,cost J e x₂))
    simp only [←Finset.mul_sum,Finset.sum_add_distrib]
  apply (mul_le_mul_of_nonneg_left zz dn).trans_eq
  ring

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 3. Weighted comparison with the population Gram matrix -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

theorem oriented_indexed_gaussian_core_half_widths {i l p:ℕ} [NeZero (i+l)] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B L a c V η C γ:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c) (vn:0≤V) (ℓ:Fin p) (ru:rate (i+l) p≤1)
    (Cn:0≤C) (γp:0<γ) (tilt:|a|≤V*sqrt (logSize (i+l) p)/sqrt ((i+l:ℕ):ℝ)) (lo h:ℝ)
    (u v:Finset (Fin p)→Rows (i+l) p→ℝ)
    (cent:∀J x,gaussianMaxCDF A (u J x)∈Icc η (1-η) ∧ gaussianMaxCDF A (v J x)∈Icc η (1-η)):
    let n:=i+l; let D:=logSize n p; let r:=rate n p; let m:=truncOrder r
    let q:=sqrt D/sqrt n; let mid:=c*sqrt n/((m:ℝ)*sqrt D); let hi:=c*sqrt n/sqrt D
    let dc:=exp (2*L)*|a|+M/mid^3+(exp (2*L)+3)*q+hi/(n:ℝ)
    let U:=saddleEnergyConstant η κ; let lam:=min κ (γ/8)
    let A₀:=3*(centerBandConstant M L c V)^2*uniformOrderConstant
    let G:=coreGeometryConstant C B U; let base:=coreGeometryBase κ K lam
    let S:=univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤m)
    let W:=fun {h:ℕ}=>summableGaussGramHalf (n:=n) (h:=h) P A B c η A₀ (4*base)
    ∀(x₁:Rows i p)(x₂:Rows l p),let x:=Fin.append x₁ x₂
    x∉centeredBandFailure C B γ mid hi lo h dc U D m →
    (∀j:Fin p,|blockAverage univ (fun w:Vec p=>cut mid (w j)) x|≤dc)→
    (∀j:Fin p,¬omitted (fun i=>x i j) lo mid hi h → |(∑i,x i j)/(n:ℝ)|≤dc)→
    (∑J∈S,(2:ℝ)^J.card*(retainedBlockSet (coreIndex J) lo mid hi h).indicator (fun y=>
      max (rawGaussianCoreSmoothedError Cn bn A J mid y (u J y)) (rawGaussianCoreSmoothedError Cn bn A J mid y (v J y))) x)≤
       G*(U+4/lam)*r*(W x₁+W x₂):=by
  intro n D r m q mid hi dc U lam A₀ G base S W x₁ x₂ x ok trim raw
  let K₁:=U+4/lam
  let qG:=quantile (gaussianMaxCDF A) η
  let H:=gaussianSaddleCap η*sqrt D
  let X:=centerBandConstant M L c V
  let zH:=fun {h:ℕ}(J:Finset (Fin p))(e:Fin J.card→Fin 3)(w:Rows h p)=>
     gaussGramHalf (n:=n) P (coreIndex J) (faceDirection e) (saddleUnitAnchor P (coreIndex J) H) B mid hi q A₀ w
  let cost:=fun {h:ℕ}(J:Finset (Fin p))(e:Fin J.card→Fin 3)(w:Rows h p)=>upperIntersection A J qG*((2*base)^J.card*zH J e w)
  have d1:1≤D:=logSize_ge_one n p
  have dp:0<D:=zero_lt_one.trans_le d1
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have qp:0<q:=div_pos (sqrt_pos.mpr dp) (sqrt_pos.mpr np)
  have mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (f:=fun y=>(y ℓ)^4) (fun _=>by positivity)).trans (data.1 ℓ).2.2.2
  have xp:0≤X:=by dsimp only [X,centerBandConstant,uniformOrderConstant];positivity
  have A0:0≤A₀:=by dsimp only [A₀,uniformOrderConstant];positivity
  have rn:0≤r:=by change 0≤D^((3:ℝ)/2)/sqrt n;positivity
  have U0:0≤U:=by dsimp only [U,saddleEnergyConstant];positivity
  have lp:0<lam:=lt_min kp (by positivity)
  have K0:0≤K₁:=by dsimp only [K₁];positivity
  have b0:0≤base:=by dsimp only [base,coreGeometryBase,orthantGeometryBase];positivity
  have G0:0≤G:=exp_nonneg _
  have m0:0≤(m:ℝ):=Nat.cast_nonneg _
  have mid0:0≤mid:=by dsimp only [mid];positivity
  have hi0:0≤hi:=by dsimp only [hi];positivity
  have dc0:0≤dc:=by dsimp only [dc];positivity
  have hp:0<H:=by
    have lg:=Real.log_nonpos ep.le eu.le
    dsimp only [H,gaussianSaddleCap];exact mul_pos (sqrt_pos.mpr (by linarith)) (sqrt_pos.mpr dp)
  have scale:r=D*q:=by dsimp only [r,q,D];rw [rate_sqrt_form];ring
  have qe:=gaussian_central_threshold A ep eu
  have cn {h:ℕ}(J)(e)(w:Rows h p):0≤cost J e w:=by
    apply mul_nonneg measureReal_nonneg;apply mul_nonneg (pow_nonneg (by positivity : 0≤2*base) _)
    dsimp only [zH,gaussGramHalf];apply mul_nonneg (exp_nonneg _)
    exact Finset.sum_nonneg fun b _=>Finset.sum_nonneg fun d _=>add_nonneg (mul_nonneg (by positivity) (by positivity)) (sq_nonneg _)
  let block:=fun (J:Finset (Fin p))=>∑e:Fin J.card→Fin 3,(cost J e x₁+cost J e x₂)
  have one(J:Finset (Fin p))(hj:J∈S):
    (retainedBlockSet (coreIndex J) lo mid hi h).indicator (fun y=>max (rawGaussianCoreSmoothedError Cn bn A J mid y (u J y)) (rawGaussianCoreSmoothedError Cn bn A J mid y (v J y))) x≤
        G*K₁*r*block J:=by
    have k1:1≤J.card:=(Finset.mem_filter.mp hj).2.1
    have ku:J.card≤m:=(Finset.mem_filter.mp hj).2.2
    let k:=J.card;let j:=coreIndex J;let Δ:=gramDiscrepancy (jitteredGram (alignedCore mid j x) 0) (blockPopulation P j)
    have k0:0≤(k:ℝ):=Nat.cast_nonneg _
    by_cases ret:x∈retainedBlockSet j lo mid hi h
    · rw [Set.indicator_of_mem ret]
      have cb:=centered_band_window (L:=L) mn cp vn Cn bn U0 k1 ku ru tilt
      have dcu:dc≤X*q:=cb.2.1
      have qr:q≤r:=by rw [scale];exact le_mul_of_one_le_left qp.le d1
      have kr:(k:ℝ)^2*q≤uniformOrderConstant:=by
        have ord:= (crossing_order_absorption ku k1 ru).1
        have a:1≤(k:ℝ):=by exact_mod_cast k1
        apply (mul_le_mul (pow_le_pow_right₀ a (by decide:2≤4)) qr qp.le (by positivity)).trans ord
      have cen:(k:ℝ)^2*(2*dc*dc+dc^2)≤q*A₀:=by
        have sq:=pow_le_pow_left₀ dc0 dcu 2
        have p:=mul_le_mul_of_nonneg_left sq (show 0≤3*(k:ℝ)^2 by positivity)
        have o:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right kr qp.le) (show 0≤3*X^2 by positivity)
        dsimp only [A₀];change _ ≤ q*(3*X^2*uniformOrderConstant)
        nlinarith only [p,o]
      have byk:base^k*(1+(k:ℝ))≤(2*base)^k:=by
        have j2:1+(k:ℝ)≤2^k:=by exact_mod_cast (show 1+k≤2^k by have h:=Nat.lt_two_pow_self (n:=k);omega)
        rw [mul_pow];exact (mul_le_mul_of_nonneg_left j2 (pow_nonneg b0 _)).trans_eq (mul_comm ..)
      have Ebd: (U*(k:ℝ)*D+4/lam)*q≤K₁*(1+(k:ℝ))*r:=by
        have cD:=le_mul_of_one_le_right (show 0≤4/lam by positivity) d1
        have z:U*(k:ℝ)*D+4/lam≤K₁*(1+(k:ℝ))*D:=by
          dsimp only [K₁];nlinarith only [cD,mul_nonneg U0 dp.le,mul_nonneg (mul_nonneg (show 0≤4/lam by positivity) k0) dp.le]
        exact (mul_le_mul_of_nonneg_right z qp.le).trans_eq (by rw [scale];ring)
      have each(t:ℝ)(ct:gaussianMaxCDF A t∈Icc η (1-η)):
         rawGaussianCoreSmoothedError Cn bn A J mid x t≤G*K₁*r*block J:=by
        let ρ:=normalizedSaddleArg t H
        have rp:|ρ|≤1:=by
          change |max t 0/H|≤1;rw [abs_of_nonneg (div_nonneg (le_max_right ..) hp.le)]
          exact (div_le_one hp).mpr (gaussian_moving_saddle_cap P A data fac ep eu ct.2)
        have gu:upperIntersection A J t≤upperIntersection A J qG:=upperIntersection_antitone A J (qe.2 _ ct.1)
        have abs:=actual_gaussian_core_price P ν A data fac kp Kp ep eu bn Cn γp J k1 ku ru x lo mid hi h dc ct.2 (add_nonneg hi0 dc0) (add_nonneg mid0 dc0) ret ok
        have mark(e:Fin k→Fin 3):(1+saddleNormalizedProduct P ν j e mid t x)*Δ≤q*(zH J e x₁+zH J e x₂):=by
          have price:=native_gram_product_split P ν wgt bn mid0 hi0 A0 qp j (faceDirection e) (saddleUnitAnchor P j H) rp x₁ x₂ ret
            (fun a=>trim (j a)) (fun a=>raw (j a) (ret a)) cen
          dsimp only [saddleNormalizedProduct]
          rw [←actual_saddle_direction P j t H hp e]
          exact price
        apply abs.trans
        change G*base^k*(U*(k:ℝ)*D+4/lam)*upperIntersection A J t*(∑e:Fin k→Fin 3,_)≤_
        rw [Finset.mul_sum];dsimp only [block];rw [Finset.mul_sum]
        apply Finset.sum_le_sum;intro e _
        let ww:=zH J e x₁+zH J e x₂
        have nn {h:ℕ}(v:Rows h p):0≤zH J e v:=by
          dsimp only [zH,gaussGramHalf];apply mul_nonneg (exp_nonneg _)
          exact Finset.sum_nonneg fun b _=>Finset.sum_nonneg fun d _=>add_nonneg (mul_nonneg (by positivity) (by positivity)) (sq_nonneg _)
        have w0:0≤ww:=add_nonneg (nn _) (nn _)
        have Gt:0≤upperIntersection A J t:=measureReal_nonneg
        have Gq:0≤upperIntersection A J qG:=measureReal_nonneg
        have er0:0≤U*(k:ℝ)*D+4/lam:=by positivity
        have z:=mul_le_mul (mul_le_mul_of_nonneg_left Ebd (pow_nonneg b0 k)) gu Gt (show 0≤base^k*(K₁*(1+(k:ℝ))*r) by positivity)
        have z2:=mul_le_mul_of_nonneg_right byk (show 0≤K₁*r*upperIntersection A J qG by positivity)
        have c:base^k*((U*(k:ℝ)*D+4/lam)*q)*upperIntersection A J t≤(2*base)^k*(K₁*r)*upperIntersection A J qG:=by
          apply z.trans;linarith only [z2]
        apply (mul_le_mul_of_nonneg_left (mark e) (show 0≤G*base^k*(U*(k:ℝ)*D+4/lam)*upperIntersection A J t by positivity)).trans
        apply (le_of_eq (by ring)).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right c w0) G0).trans_eq ?_)
        dsimp only [ww,cost];ring
      exact max_le (each _ (cent J x).1) (each _ (cent J x).2)
    · rw [Set.indicator_of_not_mem ret]
      exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _=>add_nonneg (cn _ _ _) (cn _ _ _))
  have two (J)(hj:J∈S):(2:ℝ)^J.card*((retainedBlockSet (coreIndex J) lo mid hi h).indicator (fun y=>max (rawGaussianCoreSmoothedError Cn bn A J mid y (u J y)) (rawGaussianCoreSmoothedError Cn bn A J mid y (v J y))) x)≤
        G*K₁*r*((2:ℝ)^J.card*block J):=by
    rw [mul_left_comm (G*K₁*r)]
    exact mul_le_mul_of_nonneg_left (one J hj) (by positivity)
  apply (Finset.sum_le_sum (s:=S) two).trans_eq
  let cost2:=fun {h:ℕ}(J:Finset (Fin p))(e:Fin J.card→Fin 3)(w:Rows h p)=>upperIntersection A J qG*((4*base)^J.card*zH J e w)
  change (∑J∈S,G*K₁*r*((2:ℝ)^J.card*block J))=G*K₁*r*((∑J∈S,∑e:Fin J.card→Fin 3,cost2 J e x₁)+(∑J∈S,∑e:Fin J.card→Fin 3,cost2 J e x₂))
  simp only [block,cost2,cost,show (4:ℝ)*base=2*(2*base) by ring,mul_pow (2:ℝ),Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  simp only [mul_assoc,mul_left_comm,mul_comm]

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 4. Two half-sample bounds simultaneously at all central thresholds -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

def oriented_allLinearHalfWidth {n h p:ℕ} (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (B C M L c V κ K γ η:ℝ) (x:Rows h p):ℝ:=
  let η':=η/2
  let U:=saddleEnergyConstant η' κ
  let X:=centerBandConstant M L c V
  let H:=(c+X*uniformOrderConstant)*sqrt U
  let d:=fourierBandConstant C B γ U
  let base:=orthantGeometryBase κ K*fourierBandBase γ
  let A₀:=3*X^2*uniformOrderConstant
  let lam:=min κ (γ/8)
  let W:=summableHalfWidth (n:=n) P A B c η' 0 (H^2/2) (B*H) (16*base) x
  let V₁:=summableGaussGramHalf (n:=n) P A B c η' A₀ (4*coreGeometryBase κ K lam) x
  2*d*W + coreGeometryConstant C B U*(U+4/lam)*V₁+
    2*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))+2*exp 2

theorem oriented_fitted_linear_all_central_widths {i l p:ℕ} [NeZero (i+l)] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B L a c V η C γ:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c) (vn:0≤V) (ℓ:Fin p) (ru:rate (i+l) p≤1)
    (Cn:0≤C) (γp:0<γ) (tilt:|a|≤V*sqrt (logSize (i+l) p)/sqrt ((i+l:ℕ):ℝ)) (lo h:ℝ)
    (small:4*(supJitterConstant C B*sqrt (rate (i+l) p))≤1)
    (debit:localGaussianSlope K η*(supJitterConstant C B*sqrt (rate (i+l) p))≤η/2)
    (shift:32*gaussianShiftConstant C B κ K η*uniformOrderConstant*sqrt (rate (i+l) p)≤1):
    let n:=i+l;let D:=logSize n p;let r:=rate n p;let m:=truncOrder r
    let mid:=c*sqrt n/((m:ℝ)*sqrt D);let hi:=c*sqrt n/sqrt D;let q:=sqrt D/sqrt n
    let dc:=exp (2*L)*|a|+M/mid^3+(exp (2*L)+3)*q+hi/(n:ℝ)
    let S:=univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤m)
    let U:=saddleEnergyConstant (η/2) κ
    let W:=fun {h:ℕ}=>oriented_allLinearHalfWidth (n:=n) (h:=h) P A B C M L c V κ K γ η
    ∀(x₁:Rows i p)(x₂:Rows l p),let x:=Fin.append x₁ x₂
    x∉centeredBandFailure C B γ mid hi lo h dc U D m →
    (∀j:Fin p,|blockAverage univ (fun w:Vec p=>cut mid (w j)) x|≤dc)→
    (∀j:Fin p,¬omitted (fun i=>x i j) lo mid hi h → |(∑i,x i j)/(n:ℝ)|≤dc)→
    ∀s,gaussianMaxCDF A s∈Icc η (1-η) →
    (∑J∈S,(2:ℝ)^J.card*(retainedBlockSet (coreIndex J) lo mid hi h).indicator (fun w=>rawUnsmoothedError ν A J w s) x)≤r*(W x₁+W x₂):=by
  intro n D r m mid hi q dc S U W x₁ x₂ x ok trim raw s cent
  let E:=fun J:Finset (Fin p)=>retainedBlockSet (n:=n) (coreIndex J) lo mid hi h
  let wk:=fun J:Finset (Fin p)=>blockJitterWidth (retJitter C B n p J.card) n p J.card
  let hJ:=fun J:Finset (Fin p)=>if J∈S then wk J else 0
  let u:=fun (J:Finset (Fin p))(_x:Rows n p)=>s-hJ J
  let v:=fun (J:Finset (Fin p))(_x:Rows n p)=>s+hJ J
  have ep':0<η/2:=by positivity
  have eu':η/2<1:=by linarith
  let Q:=supJitterConstant C B*sqrt r
  have Q0:0≤Q:=by dsimp only [Q,supJitterConstant];positivity
  have sm:Q≤1:=by change 4*Q≤1 at small;linarith only [small,Q0]
  have uvc(J)(y):gaussianMaxCDF A (u J y)∈Icc (η/2) (1-η/2) ∧ gaussianMaxCDF A (v J y)∈Icc (η/2) (1-η/2):=by
    by_cases e:J∈S
    · have mJ:= (Finset.mem_filter.mp e).2
      have hn:0≤wk J:=sqrt_nonneg _
      have b(t:ℝ):= @jittered_cutoffs_central _ _ _ _ _ P A _ _ _ _ s t _ _ data fac Kp ep eu cent Cn bn mJ.1 mJ.2 ru
      dsimp only [u,v,hJ];rw [if_pos e]
      exact ⟨b _ (by rw [sub_sub_cancel_left,abs_neg,abs_of_nonneg hn]) sm debit,
        b _ (by rw [add_sub_cancel_left,abs_of_nonneg hn]) sm debit⟩
    · have a':gaussianMaxCDF A s∈Icc (η/2) (1-η/2):=⟨by linarith only [cent.1,ep],by linarith only [cent.2,ep]⟩
      simpa only [u,v,hJ,if_neg e,sub_zero,add_zero,and_self] using a'
  let H:=(c+centerBandConstant M L c V*uniformOrderConstant)*sqrt U
  let d:=fourierBandConstant C B γ U
  let base:=orthantGeometryBase κ K*fourierBandBase γ
  let A₀:=3*(centerBandConstant M L c V)^2*uniformOrderConstant
  let lam:=min κ (γ/8)
  let g:=coreGeometryConstant C B U*(U+4/lam)
  let W₁:=fun {h:ℕ}=>summableHalfWidth (h:=h) (n:=n) P A B c (η/2) 0 (H^2/2) (B*H) (16*base)
  let W₂:=fun {h:ℕ}=>summableGaussGramHalf (h:=h) (n:=n) P A B c (η/2) A₀ (4*coreGeometryBase κ K lam)
  let F:=fun (J:Finset (Fin p))=>(E J).indicator (fun y=>max (rawFittedSmoothedError Cn bn ν J mid y (s-wk J)) (rawFittedSmoothedError Cn bn ν J mid y (s+wk J))) x
  let Z:=fun (J:Finset (Fin p))=>(E J).indicator (fun y=>max (rawGaussianCoreSmoothedError Cn bn A J mid y (s-wk J)) (rawGaussianCoreSmoothedError Cn bn A J mid y (s+wk J))) x
  have fit:(∑J∈S,(2:ℝ)^J.card*F J)≤2*r*d*(W₁ x₁+W₁ x₂):=by
    have z:=oriented_indexed_fitted_fourier_two_half_widths P ν A data wgt bn fac kp Kp ep' eu' cp vn ℓ ru Cn γp tilt lo h u v uvc x₁ x₂ ok
    apply z.trans';apply le_of_eq;apply Finset.sum_congr rfl;intro J hj
    simp only [F,E,u,v,hJ,if_pos hj];rfl
  have gram:(∑J∈S,(2:ℝ)^J.card*Z J)≤g*r*(W₂ x₁+W₂ x₂):=by
    have z:=oriented_indexed_gaussian_core_half_widths P ν A data wgt bn fac kp Kp ep' eu' cp vn ℓ ru Cn γp tilt lo h u v uvc x₁ x₂ ok trim raw
    apply z.trans';apply le_of_eq;apply Finset.sum_congr rfl;intro J hj
    simp only [Z,E,u,v,hJ,if_pos hj];rfl
  have rawb:=oriented_desmoothed_retained_sum P ν A data fac kp Kp ep eu cent Cn bn ru small shift lo mid hi h x
  let C₁:=gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))
  have jitter:4*exp 2/(n:ℝ)^8≤4*exp 2*r:=by
    apply (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left (eighth_tail_rate (n:=n) (p:=p)) (show 0≤4*exp 2 by positivity))
  apply rawb.trans
  change (∑J∈S,(2:ℝ)^J.card*F J)+(∑J∈S,(2:ℝ)^J.card*Z J)+4*_*_*r+4*exp 2/(n:ℝ)^8≤_
  have zz:=add_le_add (add_le_add_right (add_le_add fit gram) (4*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))*r)) jitter
  apply zz.trans_eq
  change _=r*((2*d*W₁ x₁+g*W₂ x₁+2*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))+2*exp 2)+
            (2*d*W₁ x₂+g*W₂ x₂+2*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))+2*exp 2))
  ring

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 5. Expected sizes of the weighted bounds under tilted laws -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

def oriented_allLinearMeanBound (B C M L c V κ K γ η L₀ V₀:ℝ):ℝ:=
  let η':=η/2
  let U:=saddleEnergyConstant η' κ
  let X:=centerBandConstant M L₀ c V₀
  let H:=(c+X*uniformOrderConstant)*sqrt U
  let d:=fourierBandConstant C B γ U
  let base:=orthantGeometryBase κ K*fourierBandBase γ
  let A₀:=3*X^2*uniformOrderConstant
  let lam:=min κ (γ/8)
  let U':=1+saddleDirConstant η' κ
  let T:=geometricCharge M B L c U' V
  let G:=geometricCharge M B L c (3*U') V
  let f:=exp (5*(1+|T|+5*|G|+B*H))
  let z:=exp (|T|+5*|G|)
  let C₁:=4*(alignedCubicFactor B 0 (H^2/2)+4)*(7+exp (2*L)*M)
  let C₂:=4*(7*(A₀+2)+retGramSquarePrice M L c V)
  let W:=C₁*exp (((1+3*((16*base)*f))^K-1)*(-log η'))
  let V₁:=C₂*exp (((1+48*((4*coreGeometryBase κ K lam)*z))^K-1)*(-log η'))
  2*d*W + coreGeometryConstant C B U*(U+4/lam)*V₁+
    2*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))+2*exp 2

theorem oriented_all_linear_half_width_nonneg {n h p:ℕ} (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {B C M L c V κ K γ η:ℝ} (bn:0≤B) (kp:0<κ)
    (gp:0<γ) (x:Rows h p):0≤oriented_allLinearHalfWidth (n:=n) P A B C M L c V κ K γ η x:=by
  let U:=saddleEnergyConstant (η/2) κ
  let lam:=min κ (γ/8)
  let X:=centerBandConstant M L c V
  let A₀:=3*X^2*uniformOrderConstant
  have un:0≤U:=by dsimp only [U,saddleEnergyConstant];positivity
  have lp:0<lam:=lt_min kp (by positivity)
  have an:0≤A₀:=by dsimp only [A₀,uniformOrderConstant];positivity
  have d0:0≤fourierBandConstant C B γ U:=by dsimp only [fourierBandConstant,fourierPolyBase,fourierDamp];positivity
  have base0:0≤orthantGeometryBase κ K*fourierBandBase γ:=by dsimp only [orthantGeometryBase,fourierBandBase];positivity
  have Z0:0≤coreGeometryBase κ K lam:=by dsimp only [coreGeometryBase,orthantGeometryBase];positivity
  have W0 (l₁ l₂ Λ z:ℝ)(z0:0≤z):0≤summableHalfWidth (n:=n) P A B c (η/2) l₁ l₂ Λ z x:=by
    unfold summableHalfWidth
    apply Finset.sum_nonneg;intro J _;apply Finset.sum_nonneg;intro e _
    apply mul_nonneg measureReal_nonneg;apply mul_nonneg (pow_nonneg z0 _)
    dsimp only [actualMarkHalf];apply mul_nonneg (exp_nonneg _);apply Finset.sum_nonneg;intro _ _;apply Finset.sum_nonneg;intro _ _
    dsimp only [splitMarkWidth,halfFourth,alignedCubicFactor];positivity
  have V0(z:ℝ)(z0:0≤z):0≤summableGaussGramHalf (n:=n) P A B c (η/2) A₀ z x:=by
    unfold summableGaussGramHalf
    apply Finset.sum_nonneg;intro J _;apply Finset.sum_nonneg;intro e _
    apply mul_nonneg measureReal_nonneg;apply mul_nonneg (pow_nonneg z0 _)
    dsimp only [gaussGramHalf];apply mul_nonneg (exp_nonneg _);apply Finset.sum_nonneg;intro _ _;apply Finset.sum_nonneg;intro _ _
    exact add_nonneg (mul_nonneg (by positivity) (by positivity)) (sq_nonneg _)
  have gn:0≤gaussianShiftConstant C B κ K η:=by dsimp only [gaussianShiftConstant,gaussianSaddleCap];positivity
  dsimp only [oriented_allLinearHalfWidth]
  apply add_nonneg _ (by positivity)
  apply add_nonneg _ (by positivity)
  apply add_nonneg (mul_nonneg (mul_nonneg (by norm_num) d0) (W0 _ _ _ _ (mul_nonneg (by norm_num) base0)))
  exact mul_nonneg (mul_nonneg (exp_nonneg _) (add_nonneg un (div_nonneg (by norm_num) lp.le))) (V0 _ (mul_nonneg (by norm_num) Z0))

theorem oriented_all_linear_half_width_mean {h n p:ℕ} [NeZero h] [NeZero n] [NeZero p] (hn:h≤n)
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B L a c V η C γ L₀ V₀:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c) (vn:0≤V) (ℓ:Fin p) (ru:rate n p≤1)
    (γp:0<γ) (v₀:0≤V₀) (tilt:|a|≤V*sqrt (logSize n p)/sqrt n) (cap:|a| *(c*sqrt n/sqrt (logSize n p))≤L):
    let hi:=c*sqrt n/sqrt (logSize n p)
    let μ:=(sample P h).tilted (fun x=>∑i,a*cut hi (x i ℓ))
    let W:=oriented_allLinearHalfWidth (n:=n) (h:=h) P A B C M L₀ c V₀ κ K γ η
    Integrable W μ ∧ (∫x,W x ∂μ)≤oriented_allLinearMeanBound B C M L c V κ K γ η L₀ V₀:=by
  intro hi μ W
  let η':=η/2
  let U:=saddleEnergyConstant η' κ
  let X:=centerBandConstant M L₀ c V₀
  let H:=(c+X*uniformOrderConstant)*sqrt U
  let d:=fourierBandConstant C B γ U
  let base:=orthantGeometryBase κ K*fourierBandBase γ
  let A₀:=3*X^2*uniformOrderConstant
  let lam:=min κ (γ/8)
  let G:=coreGeometryConstant C B U*(U+4/lam)
  let W₁:=summableHalfWidth (h:=h) (n:=n) P A B c η' 0 (H^2/2) (B*H) (16*base)
  let W₂:=summableGaussGramHalf (h:=h) (n:=n) P A B c η' A₀ (4*coreGeometryBase κ K lam)
  let D:=2*gaussianShiftConstant C B κ K η*exp (((33:ℝ)^K-1)*(-log η))
  have mn:0≤M:=(integral_nonneg (μ:=(P:Measure (Vec p))) (f:=fun y=>(y ℓ)^4) (fun _=>by positivity)).trans (data.1 ℓ).2.2.2
  have ep':0<η':=by dsimp only [η'];positivity
  have eu':η'<1:=by dsimp only [η'];linarith
  have a0:0≤A₀:=by dsimp only [A₀,uniformOrderConstant];positivity
  have H0:0≤H:=by dsimp only [H,X,centerBandConstant,uniformOrderConstant];positivity
  have b0:0≤base:=by dsimp only [base,orthantGeometryBase,fourierBandBase];positivity
  have lp:0<lam:=lt_min kp (by positivity)
  have z0:0≤coreGeometryBase κ K lam:=by dsimp only [coreGeometryBase,orthantGeometryBase];positivity
  have x0:0≤2*d:=by dsimp only [d,fourierBandConstant,fourierPolyBase,fourierDamp];positivity
  have G0:0≤G:=by dsimp only [G,coreGeometryConstant,U,saddleEnergyConstant];positivity
  have dD:0≤logSize n p:=zero_le_one.trans (logSize_ge_one n p)
  have hi0:0≤hi:=by dsimp only [hi];positivity
  let g:=fun y:Vec p=>a*cut hi (y ℓ)
  have gm:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have bd(y):|g y|≤L:=by change |a*cut hi (y ℓ)|≤L;rw [abs_mul];exact (mul_le_mul_of_nonneg_left (abs_cut_cap hi0 _) (abs_nonneg a)).trans cap
  have eq:μ=sample (crossingRowLaw P hi0 cap ℓ) h:=sample_tilt_eq P g gm bd h
  letI : IsProbabilityMeasure μ:=by rw [eq];infer_instance
  have one:=summed_half_width_mean hn P ν A data wgt bn fac kp Kp ep' eu' cp vn ℓ ru tilt cap 0 (H^2/2)
    (mul_nonneg bn H0) (mul_nonneg (show 0≤(16:ℝ) by norm_num) b0)
  have two:=summed_gauss_gram_mean hn P ν A data wgt bn fac kp Kp ep' eu' cp vn ℓ ru tilt cap a0
    (mul_nonneg (show 0≤(4:ℝ) by norm_num) z0)
  have I₁:Integrable (fun x=>2*d*W₁ x) μ:=one.1.const_mul (2*d)
  have I₂:Integrable (fun x=>G*W₂ x) μ:=two.1.const_mul G
  refine ⟨((I₁.add I₂).add (integrable_const D)).add (integrable_const (2*exp 2)),?_⟩
  change (∫x,(2*d*W₁ x+G*W₂ x+D)+2*exp 2 ∂μ)≤_
  have a₁:(∫x,2*d*W₁ x+G*W₂ x ∂μ)=(∫x,2*d*W₁ x ∂μ)+(∫x,G*W₂ x ∂μ):=integral_add I₁ I₂
  have a₂:(∫x,2*d*W₁ x+G*W₂ x+D ∂μ)=(∫x,2*d*W₁ x+G*W₂ x ∂μ)+(∫_:Rows h p,D ∂μ):=integral_add (I₁.add I₂) (integrable_const D)
  have a₃:(∫x,2*d*W₁ x+G*W₂ x+D+2*exp 2 ∂μ)=(∫x,2*d*W₁ x+G*W₂ x+D ∂μ)+(∫_:Rows h p,2*exp 2 ∂μ):=
    integral_add ((I₁.add I₂).add (integrable_const D)) (integrable_const (2*exp 2))
  rw [a₃,a₂,a₁,integral_const_mul,integral_const_mul,integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul]
  exact add_le_add_right (add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left one.2 x0) (mul_le_mul_of_nonneg_left two.2 G0)) D) _

theorem oriented_all_linear_half_width_measurable {n p h:ℕ} (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (B C M L c V κ K γ η:ℝ):
    Measurable (oriented_allLinearHalfWidth (n:=n) (h:=h) P A B C M L c V κ K γ η):=by
  have field(l₁ l₂ Λ z:ℝ):Measurable (summableHalfWidth (n:=n) (h:=h) P A B c (η/2) l₁ l₂ Λ z):=by
    dsimp only [summableHalfWidth]
    apply Finset.measurable_sum;intro J _;apply Finset.measurable_sum;intro e _
    apply Measurable.const_mul;apply Measurable.const_mul
    exact (both_half_prices_measurable P (coreIndex J) _ _ B _ _ _ _ 0 0).1
  have gram(A₀ z:ℝ):Measurable (summableGaussGramHalf (n:=n) (h:=h) P A B c (η/2) A₀ z):=by
    dsimp only [summableGaussGramHalf]
    apply Finset.measurable_sum;intro J _;apply Finset.measurable_sum;intro e _
    apply Measurable.const_mul;apply Measurable.const_mul
    exact (both_half_prices_measurable P (coreIndex J) _ _ B _ _ 0 0 _ _).2
  change Measurable (fun w:Rows h p=>oriented_allLinearHalfWidth (n:=n) P A B C M L c V κ K γ η w)
  dsimp only [oriented_allLinearHalfWidth]
  exact ((((field _ _ _ _).const_mul _).add ((gram _ _).const_mul _)).add_const _).add_const _

def oriented_prescribedLinearWidth {h n p:ℕ} (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (B C M c κ K η:ℝ) (x:Rows h p):ℝ:=
  rate n p*oriented_allLinearHalfWidth (n:=n) P A B C M 0 c 0 κ K κ η x

def oriented_prescribedLinearBound (B C M c κ K η:ℝ):ℝ:=
  let V:=gaussianSaddleCap η
  oriented_allLinearMeanBound B C M (c*V) c V κ K κ η 0 0

theorem oriented_actual_linear_crossing_budget {h n p:ℕ} [NeZero h] [NeZero n] [NeZero p] (hn:h≤n)
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B c η C s:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1) (cp:0<c) (ru:rate n p≤1)
    (cent:gaussianMaxCDF A s∈Icc η (1-η)):
    let D:=logSize n p;let r:=rate n p;let hi:=c*sqrt n/sqrt D
    let μ:=sample P h
    let τ:=fun j:Fin p=>μ.tilted (fun x=>∑i,(s/sqrt n)*cut hi (x i j))
    let w:=oriented_prescribedLinearWidth (n:=n) (h:=h) P A B C M c κ K η
    let V:=oriented_prescribedLinearBound B C M c κ K η
    Measurable w ∧ (∀x,0≤w x) ∧ Integrable w μ ∧ (∫x,w x ∂μ)≤V*r ∧
       ∀j,Integrable w (τ j) ∧ (∫x,w x ∂τ j)≤V*r:=by
  intro D r hi μ τ w price
  let V:=gaussianSaddleCap η
  let L:=c*V
  let W:=oriented_allLinearHalfWidth (h:=h) (n:=n) P A B C M 0 c 0 κ K κ η
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sp:0<sqrt D:=sqrt_pos.mpr dp
  have tp:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have vp:0≤V:=sqrt_nonneg _
  have rn:0≤r:=by change 0≤D^((3:ℝ)/2)/sqrt n;positivity
  have h0:0≤hi:=by dsimp only [hi];positivity
  have cap:|s|≤V*sqrt D:=gaussian_central_absolute P A data fac ep eu cent
  have cap₁:|s/sqrt n|≤V*sqrt D/sqrt n:=by
    rw [abs_div,abs_of_pos tp];exact div_le_div_of_nonneg_right cap tp.le
  have cap₂:|s/sqrt n| *hi≤L:=by
    apply (mul_le_mul_of_nonneg_right cap₁ h0).trans_eq
    dsimp only [hi,L];field_simp;ring
  have sm := oriented_all_linear_half_width_measurable (n:=n) (h:=h) P A B C M 0 c 0 κ K κ η
  refine ⟨sm.const_mul _,fun x=>mul_nonneg rn (oriented_all_linear_half_width_nonneg P A bn kp kp x),?_⟩
  let tilt:=fun a:ℝ=>fun j:Fin p=>μ.tilted (fun x=>∑i,a*cut hi (x i j))
  have base(a:ℝ)(j:Fin p)(small:|a|≤V*sqrt D/sqrt n)(acap:|a| *hi≤L):
      Integrable w (tilt a j) ∧ (∫x,w x ∂tilt a j)≤price*r:=by
    have m:=oriented_all_linear_half_width_mean (L₀:=0) (V₀:=0) (C:=C) hn P ν A data wgt bn fac kp Kp ep eu cp vp j ru kp le_rfl small acap
    refine ⟨m.1.const_mul _,?_⟩
    change (∫x,r*W x ∂tilt a j)≤_
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left m.2 rn).trans_eq (mul_comm ..)
  have orig:tilt 0 0=μ:=by dsimp only [tilt];simp only [zero_mul,Finset.sum_const_zero];exact tilted_zero _
  have o:=base 0 0 (by rw [abs_zero];positivity) (by rw [abs_zero,zero_mul];dsimp only [L];positivity)
  rw [orig] at o
  exact ⟨o.1,o.2,fun j=>base _ j cap₁ cap₂⟩

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 6. A common exceptional set for all choices of signs -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p k : ℕ}

abbrev Orient (p:ℕ) := Fin p → Bool

def pm (b:Bool) : ℝ := if b then 1 else -1
def reflect (s:Orient p) (x:Vec p) : Vec p := fun j => pm (s j)*x j
def rows (s:Orient p) (x:Rows n p) : Rows n p := fun i => reflect s (x i)
def factor (s:Orient p) (A:Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => pm (s i)*A i j
def restrictTo (s:Orient p) (J:Fin k→Fin p) : Orient k := fun j=>s (J j)

@[simp] theorem pm_abs (b:Bool) : |pm b|=1 := by cases b <;> simp [pm]
@[simp] theorem pm_sq (b:Bool) : (pm b)^2=1 := by cases b <;> norm_num [pm]
@[simp] theorem pm_four (b:Bool) : (pm b)^4=1 := by cases b <;> norm_num [pm]
theorem cut_pm (b:Bool) (t x:ℝ) : cut t (pm b*x)=pm b*cut t x := by
  simp only [cut, abs_mul, pm_abs, one_mul]; split <;> simp
theorem reflect_meas (s:Orient p) : Measurable (reflect s) := by unfold reflect;fun_prop
theorem rows_meas (s:Orient p) : Measurable (rows (n:=n) s) :=
  measurable_pi_lambda _ fun i => (reflect_meas _).comp (measurable_pi_apply i)

theorem preserved_energy (s:Orient k) (x:Vec k) : energy (reflect s x)=energy x := by
  simp only [energy,reflect,mul_pow,pm_sq,one_mul]
theorem project_eq (s:Orient k) (x:Rows n k) (y:Vec k) :
    project (rows s x) y=project x (reflect s y) := by
  funext i
  simp only [project,rows,reflect,mul_assoc,mul_left_comm,mul_comm]
theorem omitted_iff (s:Orient p) (x:Rows n p) (j:Fin p) (u v w h:ℝ) :
    omitted (fun i=>rows s x i j) u v w h ↔ omitted (fun i=>x i j) u v w h := by
  simp only [omitted,hit,middle,rows,reflect,abs_mul,pm_abs,one_mul,mul_pow,pm_sq]
theorem retain (s:Orient p) (x:Rows n p) (J:Fin k→Fin p) (u v w h:ℝ) :
    rows s x ∈ retainedBlockSet J u v w h ↔ x ∈ retainedBlockSet J u v w h := by
  simp only [retainedBlockSet,mem_setOf_eq,omitted_iff]
theorem centered (s:Orient p) (x:Rows n p) (J:Fin k→Fin p) :
    centeredDesign J (rows s x)=rows (restrictTo s J) (centeredDesign J x) := by
  funext i j
  simp only [centeredDesign,rows,reflect,restrictTo,← Finset.mul_sum]; ring
theorem aligned (s:Orient p) (x:Rows n p) (J:Fin k→Fin p) (v:ℝ) :
    alignedCore v J (rows s x)=rows (restrictTo s J) (alignedCore v J x) := by
  funext i j
  simp only [alignedCore,designShift,cutCore,rows,reflect,restrictTo,cut_pm,←Finset.mul_sum];ring
theorem active (s:Orient p) (x:Rows n p) (J:Fin k→Fin p) (v:ℝ) :
    activeRows J v (rows s x)=activeRows J v x := by
  simp only [activeRows,energy,rows,reflect,mul_pow,pm_sq,one_mul]
theorem push_band (s:Orient k) (A C:Rows n k) {θ:Vec k} {I:Finset (Fin n)}
    {B:ℝ} {w:BandParameters} (ok:bandConditions B A C (reflect s θ) w I) :
    bandConditions B (rows s A) (rows s C) θ w I := by
  rcases ok with ⟨a,b,c,d,e,f,g,h,i,j,l⟩
  refine ⟨a,b,c,d,e,fun z m=>congrArg (reflect s) (f z m),?_,?_,?_,?_,?_⟩
  · rwa [project_eq]
  · rwa [project_eq]
  · rwa [project_eq]
  · intro y hy
    rw [project_eq]
    exact j (reflect s y) (by rwa [preserved_energy])
  · intro y
    simpa only [project_eq,preserved_energy] using l (reflect s y)

theorem band_bad (s:Orient p) (x:Rows n p) {A B κ mid top lo h dc U D:ℝ} {m:ℕ}
    (bad:rows s x ∈ centeredBandFailure A B κ mid top lo h dc U D m) :
    x ∈ centeredBandFailure A B κ mid top lo h dc U D m := by
  rcases bad with ⟨k,hk,J,ret,θ,hθ,hfail⟩
  let a:=restrictTo s J
  refine ⟨k,hk,J,fun j=>fun e=>ret j ((omitted_iff s x (J j) _ _ _ _).mpr e),reflect a θ,
    by rwa [preserved_energy],?_⟩
  intro good
  have fix:(∑j,|reflect a θ j|)=∑j,|θ j|:=by simp only [reflect,abs_mul,pm_abs,one_mul]
  rw [fix] at good
  rw [centered,aligned,active] at hfail
  exact hfail (push_band a _ _ good)

theorem same_exception (s:Orient p) (x:Rows n p) {M κ B c C U:ℝ}
    (ok:x∉originalLinearBandBad M κ B c C U) :
    rows s x∉originalLinearBandBad M κ B c C U := by
  intro bad
  apply ok
  rcases bad with bad|⟨j,bad⟩
  · exact Or.inl (band_bad s x bad)
  · refine Or.inr ⟨j,?_⟩
    simp only [omitted_iff] at bad
    simpa only [blockAverage,rows,reflect,cut_pm,←Finset.mul_sum, mul_div_assoc,
      abs_mul,pm_abs,one_mul] using bad

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 7. Reflections preserve the data class and the Gaussian cube -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
open SelfNormalized.WildCube (curve)
variable {p n:ℕ} {κ K M:ℝ}
def law (s:Orient p) (P:ProbabilityMeasure (Vec p)) : ProbabilityMeasure (Vec p) :=
  P.map (reflect_meas s).aemeasurable
theorem sample_law (s:Orient p) (P:ProbabilityMeasure (Vec p)) (n:ℕ) :
    MeasurePreserving (rows s) (sample P n) (sample (law s P) n) := by
  exact measurePreserving_pi _ _ (f:=fun _=>reflect s) (fun _=>⟨reflect_meas s,rfl⟩)
theorem rotated (s:Orient p) (P:ProbabilityMeasure (Vec p))
    (data:dataClass P M κ K) : dataClass (law s P) M κ K := by
  have e (f:Vec p→ℝ) (m:Measurable f) :
      (∫x,f x ∂(law s P:Measure (Vec p)))=∫x,f (reflect s x) ∂(P:Measure (Vec p)) :=
    integral_map (reflect_meas _).aemeasurable m.aestronglyMeasurable
  constructor
  · intro j
    obtain ⟨a,b,c,d⟩:=data.1 j
    refine ⟨?_,?_,?_,?_⟩
    · rw [e _ (measurable_pi_apply j)]
      simp only [reflect,integral_const_mul,a,mul_zero]
    · rw [e _ (by fun_prop)]
      simpa only [reflect,mul_pow,pm_sq,one_mul] using b
    · apply (integrable_map_measure (by apply Measurable.aestronglyMeasurable; fun_prop) (reflect_meas _).aemeasurable).mpr
      simpa only [Function.comp_def,reflect,mul_pow,pm_four,one_mul] using c
    · rw [e _ (by fun_prop)]
      simpa only [reflect,mul_pow,pm_four,one_mul] using d
  · intro z
    dsimp only
    rw [e _ (by fun_prop)]
    simpa only [reflect,mul_pow,pm_sq,one_mul,mul_one,mul_left_comm,mul_comm,mul_assoc] using data.2 (reflect s z)

theorem factor_ok (s:Orient p) {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) :
    ∀i j,(∑l,factor s A i l*factor s A j l)=WildCountSupport.Specification.correl (law s P) i j := by
  intro i j
  calc
    _=pm (s i)*pm (s j)*(∑l,A i l*A j l) := by
      rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro l _
      change pm _*_* (pm _*_)=_;ring
    _=_:=by
      rw [fac]
      unfold WildCountSupport.Specification.correl law
      rw [ProbabilityMeasure.toMeasure_map,integral_map (reflect_meas s).aemeasurable (by apply Measurable.aestronglyMeasurable;fun_prop),←integral_const_mul]
      apply integral_congr_ae;filter_upwards with x
      dsimp only [reflect];ring

theorem obs_eq (s:Orient p) (A:Matrix (Fin p) (Fin p) ℝ) (g:Vec p) :
    correlatedObservation (factor s A) g = reflect s (correlatedObservation A g) := by
  funext j
  change (∑l,pm (s j)*A j l*g l)=pm (s j)*(∑l,A j l*g l)
  simp only [Finset.mul_sum,mul_assoc]

def modulus {α:Type*} (X:α→Vec p) (x:α) : Vec p := fun j=>|X x j|

theorem cube_eq (A:Matrix (Fin p) (Fin p) ℝ) (t:ℝ) :
    curve A t = maskCDF (standardArray p) univ (modulus (correlatedObservation A)) t := by
  rw [Move.absolute_cdf]
  unfold maskCDF
  congr 1;ext g
  simp only [Set.mem_inter_iff,Move.upper,Set.mem_preimage,Set.mem_setOf_eq,modulus,
    correlatedObservation,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib,Finset.mem_univ,
    forall_true_left,abs_le,neg_le,forall_and,and_comm]
theorem curve_eq (s:Orient p) (A:Matrix (Fin p) (Fin p) ℝ) (t:ℝ) :
    curve (factor s A) t = curve A t := by
  rw [cube_eq,cube_eq]
  have e:modulus (correlatedObservation (factor s A))=modulus (correlatedObservation A):=by
    funext g j
    simp only [modulus,obs_eq,reflect,abs_mul,pm_abs,one_mul]
  rw [e]

theorem central (s:Orient p) (A:Matrix (Fin p) (Fin p) ℝ) {t η:ℝ} (ep:0<η)
    (tc:curve A t ∈ Icc η (1-η)) :
    gaussianMaxCDF (factor s A) t ∈ Icc (η/2) (1-η/2) :=
  Move.central_abs _ ep (by rwa [curve_eq])

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 8. Counting all signs on a coordinate subset -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {p:ℕ}
def avg (f:Orient p→ℝ) : ℝ := (∑s,f s)/(2:ℝ)^p
theorem avg_le {f g:Orient p→ℝ} (m:∀s, f s≤g s) : avg f≤avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _=>m i) (by positivity)
theorem avg_add (f g:Orient p→ℝ) : avg (fun s=>f s+g s)=avg f+avg g := by
  simp only [avg,sum_add_distrib,add_div]
theorem avg_mul (u:ℝ) (f:Orient p→ℝ) : avg (fun s=>u*f s)=u*avg f := by
  simp only [avg,← Finset.mul_sum,mul_div_assoc]
theorem avg_const (p:ℕ) (u:ℝ) : avg (fun _:Orient p=>u)=u := by
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Orient,Fintype.card_fun,
    Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  field_simp
theorem sum_avg {ι:Type*} (I:Finset ι) (f:ι→Orient p→ℝ) :
    (∑j∈I,avg (f j))=avg (fun s=>∑j∈I,f j s) := by
  unfold avg;rw [←sum_div,Finset.sum_comm]
theorem avg_sub (f g:Orient p→ℝ) : |avg f-avg g|≤avg (fun s=>|f s-g s|) := by
  unfold avg;rw [←sub_div,←sum_sub_distrib,abs_div,abs_of_pos (by positivity : 0<(2:ℝ)^p)]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs ..) (by positivity)

theorem split_coord (t x:ℝ) (ht:0≤t) :
    (∑a:Bool, (2:ℝ)*(if t<pm a*x then 1 else 0))=2*(if t < |x| then 1 else 0) := by
  simp only [Fintype.sum_bool,pm,if_true,Bool.false_eq_true,if_false,one_mul,neg_one_mul]
  by_cases hx:t<x
  · have hn:¬t< -x:=by linarith
    simp [lt_abs,hx,hn]
  · simp [lt_abs,hx]

theorem subsets (x:Vec p) (J:Finset (Fin p)) {t:ℝ} (ht:0≤t) :
    (if ∀j∈J,t < |x j| then (1:ℝ) else 0) =
    avg (fun s:Orient p=>(2:ℝ)^J.card*(if ∀j∈J,t<reflect s x j then (1:ℝ) else 0)) := by
  let f:=fun (j:Fin p) (b:Bool)=> if j∈J then (2:ℝ)*(if t<pm b*x j then 1 else 0) else 1
  have row (s:Orient p):(∏j,f j (s j))=(2:ℝ)^J.card*(if ∀j∈J,t<reflect s x j then (1:ℝ) else 0) := by
    dsimp only [f]
    rw [Finset.prod_ite_mem _ _ (fun j=>(2:ℝ)*(if t<pm (s j)*x j then 1 else 0)),Finset.univ_inter,prod_mul_distrib,prod_const,prod_boole]
    simp only [reflect];split_ifs <;> rfl
  have col (j:Fin p):(∑b,f j b)=(2:ℝ)*(if j∈J then (if t < |x j| then 1 else 0) else 1):=by
    by_cases hj:j∈J
    · simpa only [f,if_pos hj] using split_coord t (x j) ht
    · simp [f,hj]
  unfold avg
  simp_rw [←row]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin p=>Bool) f]
  simp_rw [col]
  rw [prod_mul_distrib,prod_const,Finset.card_univ,Fintype.card_fin,
      prod_ite_mem _ _ (fun j=>if t < |x j| then (1:ℝ) else 0),Finset.univ_inter,prod_boole]
  field_simp

variable {α:Type*} [MeasurableSpace α]
theorem exceed_meas (X:α→Vec p) (xm:∀j,Measurable (fun a=>X a j)) (J:Finset (Fin p)) (t:ℝ) :
    MeasurableSet (exceed X J t) := by
  unfold exceed
  simp only [Set.setOf_forall]
  exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>measurableSet_lt measurable_const (xm j)

theorem all_signs (μ:Measure α) [IsProbabilityMeasure μ] (X:α→Vec p)
    (xm:∀j,Measurable (fun a=>X a j)) (J:Finset (Fin p)) {t:ℝ} (ht:0≤t) :
    μ.real (exceed (modulus X) J t) =
    avg (fun s:Orient p=>(2:ℝ)^J.card*μ.real (exceed (reflect s ∘ X) J t)) := by
  let E:=exceed (modulus X) J t
  let F:=fun s:Orient p=>exceed (reflect s ∘ X) J t
  have em:MeasurableSet E:=exceed_meas _ (fun j=>(xm j).abs) _ _
  have fm(s):MeasurableSet (F s):=exceed_meas _ (fun j=>(xm j).const_mul _) _ _
  have eq (a:α): E.indicator (1:α→ℝ) a=avg (fun s=>(2:ℝ)^J.card*(F s).indicator (1:α→ℝ) a):=by
    simpa only [E,F,Set.indicator,exceed,Set.mem_setOf_eq,modulus,Pi.one_apply,Function.comp_apply] using subsets (X a) J ht
  rw [←integral_indicator_one em]
  simp_rw [eq]
  unfold avg
  rw [integral_div,integral_finset_sum]
  · apply congrArg (fun z=>z/(2:ℝ)^p);apply Finset.sum_congr rfl;intro s _
    rw [integral_const_mul,integral_indicator_one (fm s)]
  · exact fun s _=>((integrable_const (1:ℝ)).indicator (fm s)).const_mul _

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 9. Inclusion and exclusion with sign averaging -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.WildCube (curve)
variable {p:ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
theorem sieve (μ:Measure α) [IsProbabilityMeasure μ] (ν:Measure β) [IsProbabilityMeasure ν]
    (X:α→Vec p) (Y:β→Vec p)
    (xm:∀j,Measurable (fun a=>X a j)) (ym:∀j,Measurable (fun b=>Y b j))
    (S:Finset (Fin p)) {t:ℝ} (ht:0≤t) {m:ℕ} (mp:1≤m):
    let I:=univ.filter (fun J:Finset (Fin p)=>1≤J.card ∧ J.card≤m)
    |maskCDF μ S (modulus X) t-maskCDF ν S (modulus Y) t|≤
      avg (fun s:Orient p=>∑J∈I,(2:ℝ)^J.card*(if J⊆S then
        |μ.real (exceed (reflect s ∘ X) J t)-ν.real (exceed (reflect s ∘ Y) J t)| else 0))+
      avg (fun s:Orient p=>∑J∈(univ:Finset (Fin p)).powersetCard m,
        (2:ℝ)^J.card*ν.real (exceed (reflect s ∘ Y) J t)):=by
  intro I
  let P:=atoms μ (maskPattern S (modulus X) t)
  let Q:=atoms ν (maskPattern S (modulus Y) t)
  have h:=finite_sieve P Q (fun _=>measureReal_nonneg) (fun _=>measureReal_nonneg) (m-1)
  have hm:m-1+1=m:=by omega
  rw [show P ∅=_ from mask_atom_empty μ S _ t,show Q ∅=_ from mask_atom_empty ν S _ t,hm] at h
  let f:=fun J=>|intersection P J-intersection Q J|
  have z:f ∅=0:=by
    have u : intersection P ∅=1:=by
      dsimp only [P];rw [mask_atoms μ S (modulus X) (fun j=>(xm j).abs)]
      simp [maskMass,exceed]
    have v : intersection Q ∅=1:=by
      dsimp only [Q];rw [mask_atoms ν S (modulus Y) (fun j=>(ym j).abs)]
      simp [maskMass,exceed]
    simp only [f,u,v,sub_self,abs_zero]
  apply h.trans;apply add_le_add
  · apply (filtered_sieve_levels mp f z).le.trans
    let b:=fun J:Finset (Fin p)=>fun s:Orient p=>(2:ℝ)^J.card*(if J⊆S then
        |μ.real (exceed (reflect s ∘ X) J t)-ν.real (exceed (reflect s ∘ Y) J t)| else 0)
    rw [←sum_avg I b]
    apply Finset.sum_le_sum;intro J _
    dsimp only [f,P,Q]
    rw [mask_atoms μ S (modulus X) (fun j=>(xm j).abs),mask_atoms ν S (modulus Y) (fun j=>(ym j).abs)]
    by_cases j:J⊆S
    · simp only [maskMass,b,if_pos j,all_signs μ X xm J ht,all_signs ν Y ym J ht]
      apply (avg_sub ..).trans
      apply avg_le;intro s;rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^J.card)]
    · simp [maskMass,b,j,avg_const]
  · let b:=fun J:Finset (Fin p)=>fun s:Orient p=>(2:ℝ)^J.card*ν.real (exceed (reflect s ∘ Y) J t)
    rw [←sum_avg _ b];apply Finset.sum_le_sum;intro J _
    dsimp only [b,Q]
    rw [←all_signs ν Y ym J ht,mask_atoms ν S (modulus Y) (fun j=>(ym j).abs)]
    by_cases j:J⊆S <;> simp [maskMass,j,measureReal_nonneg]

theorem last_layer [NeZero p] (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K η t:ℝ} (data:dataClass P M κ K) (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<K) (ep:0<η) (central:η≤gaussianMaxCDF A t) (m:ℕ):
    (∑J∈(univ:Finset (Fin p)).powersetCard m,(2:ℝ)^J.card*upperIntersection A J t)≤
      exp (-(m:ℝ))*exp (((1+2*exp 1)^K-1)*(-log η)):=by
  let S:=(univ:Finset (Fin p)).powersetCard m
  have all:=central_gaussian_intersection_sum P A data fac kp (show 0≤2*exp 1 by positivity) ep central
  have b:=sum_le_sum_of_subset_of_nonneg (subset_univ S)
    (f:=fun J:Finset (Fin p)=>(2*exp 1)^J.card*upperIntersection A J t)
    (fun J _ _=>mul_nonneg (pow_nonneg (by positivity) _) measureReal_nonneg)
  have eq:(exp (m:ℝ))*(∑J∈S,(2:ℝ)^J.card*upperIntersection A J t)=∑J∈S,(2*exp 1)^J.card*upperIntersection A J t:=by
    rw [mul_sum];apply sum_congr rfl;intro J hJ
    rw [(mem_powersetCard.mp hJ).2,mul_pow,←exp_nat_mul,mul_one];ring
  rw [exp_neg,←div_eq_inv_mul];apply (le_div_iff₀ (exp_pos _)).mpr
  rw [mul_comm,eq];exact b.trans all

theorem abs_mask [NeZero p] {n:ℕ} (P:ProbabilityMeasure (Vec p))
    (A:Matrix (Fin p) (Fin p) ℝ) {M κ K η c t:ℝ}(data:dataClass P M κ K)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) (kp:0<K) (ep:0<η)
    (cen:η≤gaussianMaxCDF A t) (x:Rows n p):
    |maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t-curve A t|≤
      2*supportPrice c (exp (((2:ℝ)^K-1)*(-log η))) x:=by
  let γ:=standardArray p
  letI:IsProbabilityMeasure γ:=Measure.pi.instIsProbabilityMeasure _
  let X:=correlatedObservation A
  let S:=keepColumns c x
  let E:=Move.upper A t
  let F:Set (Vec p):={g|∀j∈S,X g j≤t}
  let G:Set (Vec p):={g|∀j∈S,|X g j|≤t}
  let neg:=fun g:Vec p=>-g
  have en:=Move.upper_m A t
  have fm:MeasurableSet F:=by
    dsimp only [F];simp only [Set.setOf_forall];exact MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
      measurableSet_le (by unfold X correlatedObservation;fun_prop) measurable_const
  have sub:E⊆F:=fun _ h j _=>h j
  have key(g:Vec p)(j): X (neg g) j= -X g j:=by simp [X,neg,correlatedObservation]
  have good:E ∩ neg ⁻¹' E⊆G:=by
    intro g u j _
    exact abs_le.mpr ⟨neg_le.mp (by rw [← key];exact u.2 j),u.1 j⟩
  have bad:G\(E ∩ neg ⁻¹' E) ⊆ (F\E) ∪ neg ⁻¹' (F\E):=by
    intro g hg
    by_cases he:g∈E
    · exact Or.inr ⟨fun j hj=>by rw [key];exact neg_le.mpr (abs_le.mp (hg.1 j hj)).1,fun z=>hg.2 ⟨he,z⟩⟩
    · exact Or.inl ⟨fun j hj=>(abs_le.mp (hg.1 j hj)).2,he⟩
  rw [Move.absolute_cdf]
  change |γ.real G-γ.real (E ∩ neg ⁻¹' E)|≤_
  rw [←measureReal_diff good (en.inter (en.preimage (Move.flip _).measurable)),abs_of_nonneg measureReal_nonneg]
  apply ((measureReal_mono bad).trans (measureReal_union_le ..)).trans
  rw [(Move.flip p).measureReal_preimage (fm.diff en).nullMeasurableSet,←two_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [measureReal_diff sub en]
  exact (le_abs_self _).trans (gaussian_mask_cost P A data fac kp ep cen x)

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 10. The retained linear statistic -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open WildCountSupport.PopulationAssembly (correlatedObservation standardArray)
open SelfNormalized.WildCube (curve)
variable {n p k l:ℕ}
def linCDF (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) (t:ℝ) : ℝ :=
  (sample ν n).real {w|∀j∈keepColumns c x, |∑i,centeredDesign id x i j*w i|≤t}

def width (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (B C M c κ K e:ℝ) (x:Rows k p) : ℝ :=
  avg (fun s:Orient p=>oriented_prescribedLinearWidth (n:=n) (law s P) (factor s A) B C M c κ K e (rows s x))

def truncCost (K e:ℝ) := exp (((1+2*exp 1)^K-1)*(-log e))
def maskCost (K e:ℝ) := exp (((2:ℝ)^K-1)*(-log e))

theorem linear_bound {k l p:ℕ} [NeZero (k+l)] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B c e C:ℝ} (data:dataClass P M κ K) (weights:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<e) (eu:e<1) (cp:0<c) (Cn:0≤C)
    (ru:rate (k+l) p≤1)
    (small:4*(supJitterConstant C B*sqrt (rate (k+l) p))≤1)
    (debit:localGaussianSlope K e*(supJitterConstant C B*sqrt (rate (k+l) p))≤e/2)
    (shift:32*gaussianShiftConstant C B κ K e*uniformOrderConstant*sqrt (rate (k+l) p)≤1)
    (x:Rows (k+l) p) (t:ℝ) (ht:0≤t) (tc:∀s:Orient p,gaussianMaxCDF (factor s A) t∈Icc e (1-e))
    (ca:e≤gaussianMaxCDF A t):
    let N:=k+l; let r:=rate N p;let U:=saddleEnergyConstant (e/2) κ
    let W:=fun {h:ℕ}=>width (k:=h) N P A B C M c κ K e
    x∉originalLinearBandBad M κ B c C U →
    |linCDF ν c x t-curve A t|≤
      W (halves k l x).1 + W (halves k l x).2 + r*truncCost K e + 2*supportPrice c (maskCost K e) x:=by
  intro N r U W good
  let D:=logSize N p;let m:=truncOrder r
  let lo:=c*sqrt N/((m:ℝ)*D)
  let h:=1/((m:ℝ)*D)
  let mid:=c*sqrt N/((m:ℝ)*sqrt D)
  let hi:=c*sqrt N/sqrt D
  let x₁:=(halves k l x).1;let x₂:=(halves k l x).2
  have xx:Fin.append x₁ x₂=x:=recover_halves ..
  let γ:=standardArray p
  letI:IsProbabilityMeasure γ:=Measure.pi.instIsProbabilityMeasure _
  let Kx:=keepColumns c x
  let X:=fun w:Vec N=>linearVector (centeredDesign id x) w
  let Y:=correlatedObservation A
  have xm(j):Measurable (fun w=>X w j):=by unfold X linearVector;fun_prop
  have ym(j):Measurable (fun w=>Y w j):=by unfold Y correlatedObservation;fun_prop
  have rp:0<r:=by change 0<rate N p;rw [rate_sqrt_form];have d:=logSize_ge_one N p;have nn:0<(N:ℝ):=Nat.cast_pos.mpr (NeZero.pos N);positivity
  obtain ⟨m1,tail⟩:=trunc_order_price rp ru
  have mask:linCDF ν c x t=maskCDF (sample ν N) Kx (modulus X) t:=by
    unfold linCDF maskCDF
    congr 1;ext w;change (∀j∈Kx,|∑i,centeredDesign id x i j*w i|≤t)↔∀j∈Kx,|X w j|≤t
    simp only [X,linearVector,mul_comm]
  have step:=sieve (sample ν N) γ X Y xm ym Kx ht m1
  rw [mask]
  apply (abs_sub_le _ (maskCDF γ Kx (modulus Y) t) _).trans
  apply add_le_add _ (abs_mask P A data fac Kp ep ca x)
  apply step.trans;apply add_le_add
  · dsimp only [W,width];rw [←avg_add]
    apply avg_le;intro s
    have g:=of_good_original_linear_band _ (same_exception s x good)
    have app:Fin.append (rows s x₁) (rows s x₂)=rows s x:=by
      conv => rhs;rw [←xx]
      funext i;cases i using Fin.addCases <;> simp [rows]
    have no:=oriented_fitted_linear_all_central_widths (law s P) ν (factor s A) (rotated s P data) weights bn
      (factor_ok s fac) kp Kp ep eu cp (V:=0) le_rfl (0:Fin p) ru Cn kp (L:=0) (a:=0)
      (by simp) lo h small debit shift (rows s x₁) (rows s x₂)
    simp only [zero_mul,exp_zero,abs_zero,mul_zero,zero_add,show (1:ℝ)+3=4 by norm_num,app] at no
    have b:=no g.1 g.2.1 g.2.2 t (tc s)
    unfold oriented_prescribedLinearWidth;rw [←mul_add]
    apply le_trans _ b
    apply le_of_eq;apply Finset.sum_congr rfl;intro J _
    apply congrArg ((2:ℝ)^J.card * ·)
    let E:=retainedBlockSet (n:=N) (coreIndex J) lo mid hi h
    have idx:(rows s x∈E)↔J⊆Kx:=by
      dsimp only [E];rw [retain]
      change (∀i, x∉omittedColumn c (coreIndex J i))↔J⊆Kx
      rw [all_coreIndices J (fun j=>x∉omittedColumn c j)]
      exact forall_congr' fun j=>imp_congr_right fun _=>(mem_keep c x j).symm
    by_cases hj:J⊆Kx
    · rw [if_pos hj,Set.indicator_of_mem (idx.mpr hj)]
      have es:exceed (reflect s ∘ X) J t={b|∀i,t<linearVector (centeredDesign (coreIndex J) (rows s x)) b i}:=by
        ext b
        change (∀j∈J,t<reflect s (X b) j)↔_
        rw [←all_coreIndices J (fun j=>t<reflect s (X b) j)]
        change _ ↔ ∀i,t<linearVector (centeredDesign (coreIndex J) (rows s x)) b i
        apply forall_congr';intro i
        rw [centered]
        simp only [X,linearVector,rows,reflect,restrictTo,Finset.mul_sum,
          centeredDesign,id_eq,mul_left_comm,mul_comm,mul_assoc]
      have gs:reflect s ∘ Y=correlatedObservation (factor s A):=funext fun g=>(obs_eq s A g).symm
      rw [es,gs];rfl
    · rw [if_neg hj];exact (Set.indicator_of_not_mem (fun hh=>hj (idx.mp hh)) _).symm
  · apply le_trans _ (avg_const p (r*truncCost K e)).le
    apply avg_le;intro s
    have gs:reflect s ∘ Y=correlatedObservation (factor s A):=funext fun g=>(obs_eq s A g).symm
    rw [gs]
    exact (last_layer (law s P) (factor s A) (rotated s P data) (factor_ok s fac) Kp ep (tc s).1 m).trans
      (mul_le_mul_of_nonneg_right tail (exp_nonneg _))

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 11. Recomputing both signs of every studentized coordinate -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

theorem two_sided_linear_law {n m p:ℕ} (ν:ProbabilityMeasure ℝ) (d:Fin p→Vec n) (e:Fin p→Vec m)
    (S:Finset (Fin p)) (t a:ℝ) {B L T σ:ℝ} (weights:weightClass ν B) (bn:0≤B) (sp:0<σ) (tp:0<T)
    (J:Fin p→Finset (Fin n)) (H:Fin p→Finset (Fin m))
    (dl:∀j∈S,∀i,|t*d j i|≤L) (el:∀j∈S,∀i,|t*e j i|≤L)
    (dt:∀j∈S,∀i∈J j,T*|d j i| *(2*B)≤π) (et:∀j∈S,∀i∈H j,T*|e j i| *(2*B)≤π)
    (dv:∀j∈S,σ≤∑i∈J j,(d j i)^2) (ev:∀j∈S,σ≤∑i∈H j,(e j i)^2):
    let μ:=(sample ν n).prod (sample ν m)
    let A:=fun (j:Fin p) (w:Vec n×Vec m)=>halfNumerator (d j) w.1+halfNumerator (e j) w.2
    let Q:=fun (j:Fin p) (w:Vec n×Vec m)=>halfEnergy (d j) w.1+halfEnergy (e j) w.2
    |μ.real {w|∀j∈S,|A j w/sqrt (Q j w)|≤t}-μ.real {w|∀j∈S,|A j w|≤t}|≤
      2*∑j∈S,(fullHalfPrice B L T σ t a (d j) (e j)+fullHalfPrice B L T σ t (1-a) (e j) (d j)):=by
  intro μ A Q
  let F:Set (Vec n×Vec m):={w|∀j∈S,|A j w/sqrt (Q j w)|≤t}
  let G:Set (Vec n×Vec m):={w|∀j∈S,|A j w|≤t}
  let Bad:=fun j:Fin p=>halfSlab (d j) (e j) t a∪Prod.swap ⁻¹' halfSlab (e j) (d j) t (1-a)
  let Low:=fun j:Fin p=>halfSlab (-(d j)) (-(e j)) t a∪Prod.swap ⁻¹' halfSlab (-(e j)) (-(d j)) t (1-a)
  let U:=(⋃j∈S,Bad j)∪(⋃j∈S,Low j)
  have cover(w)(h:¬(w∈F ↔ w∈G)):w∈U:=by
    have ex:∃j∈S,¬(|A j w/sqrt (Q j w)|≤t ↔ |A j w|≤t):=by
      by_contra! no;exact h ⟨fun hit j hj=>(no j hj).mp (hit j hj),fun hit j hj=>(no j hj).mpr (hit j hj)⟩
    obtain ⟨j,hj,del⟩:=ex
    by_cases upper:(A j w/sqrt (Q j w)≤t ↔ A j w≤t)
    · have lower:¬ (- (A j w/sqrt (Q j w))≤t ↔ -A j w≤t):=by
        intro hl;apply del;simp only [abs_le,show ∀x:ℝ,-t≤x ↔ -x≤t from fun x=>neg_le.symm,hl,upper]
      right;apply mem_iUnion.mpr;refine ⟨j,mem_iUnion.mpr ⟨hj,?_⟩⟩
      apply two_half_decision (-d j) (-e j) w a t
      simpa only [A,Q,halfNumerator,halfEnergy,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,
          neg_sq,←neg_add,neg_div] using lower
    · exact Or.inl (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,two_half_decision (d j) (e j) w a t upper⟩⟩)
  have one(j)(hj:j∈S):μ.real (Bad j)≤fullHalfPrice B L T σ t a (d j) (e j)+fullHalfPrice B L T σ t (1-a) (e j) (d j):=by
    apply (measureReal_union_le _ _).trans;apply add_le_add
    · exact ordinary_full_fitted_half_strip ν (d j) (e j) t a weights bn (H j) sp tp (dl j hj) (el j hj) (et j hj) (ev j hj)
    · have h:=ordinary_full_fitted_half_strip ν (e j) (d j) t (1-a) weights bn (J j) sp tp (el j hj) (dl j hj) (dt j hj) (dv j hj)
      have ms:=map_measureReal_apply (μ:=μ) measurable_swap (halfSlab_meas (e j) (d j) t (1-a))
      rw [←ms];change ((Measure.map Prod.swap ((sample ν n).prod (sample ν m)))).real _≤_
      rw [Measure.prod_swap];exact h
  have low(j)(hj:j∈S):μ.real (Low j)≤fullHalfPrice B L T σ t a (d j) (e j)+fullHalfPrice B L T σ t (1-a) (e j) (d j):=by
    apply (measureReal_union_le _ _).trans;apply add_le_add
    · have b:=ordinary_full_fitted_half_strip ν (-d j) (-e j) t a weights bn (H j) sp tp
        (by simpa using dl j hj) (by simpa using el j hj) (by simpa using et j hj) (by simpa using ev j hj)
      simpa only [halfSlab,halfNumerator,halfEnergy,fullHalfPrice,Pi.neg_apply,abs_neg,neg_sq] using b
    · have b:=ordinary_full_fitted_half_strip ν (-e j) (-d j) t (1-a) weights bn (J j) sp tp
        (by simpa using el j hj) (by simpa using dl j hj) (by simpa using dt j hj) (by simpa using dv j hj)
      have ms:=map_measureReal_apply (μ:=μ) measurable_swap (halfSlab_meas (-e j) (-d j) t (1-a))
      rw [←ms];change ((Measure.map Prod.swap ((sample ν n).prod (sample ν m)))).real _≤_
      rw [Measure.prod_swap]
      simpa only [halfSlab,halfNumerator,halfEnergy,fullHalfPrice,Pi.neg_apply,abs_neg,neg_sq] using b
  have cost:μ.real U≤2*∑j∈S,(fullHalfPrice B L T σ t a (d j) (e j)+fullHalfPrice B L T σ t (1-a) (e j) (d j)):=by
    rw [two_mul];apply (measureReal_union_le _ _).trans
    exact add_le_add ((measureReal_biUnion_finset_le S Bad).trans (sum_le_sum one))
     ((measureReal_biUnion_finset_le S Low).trans (sum_le_sum low))
  have left:F⊆G∪U:=by intro w hw;by_cases b:w∈G;exact Or.inl b;exact Or.inr (cover w (fun iff=>b (iff.mp hw)))
  have right:G⊆F∪U:=by intro w hw;by_cases b:w∈F;exact Or.inl b;exact Or.inr (cover w (fun iff=>b (iff.mpr hw)))
  have l:=((measureReal_mono (μ:=μ) left).trans (measureReal_union_le _ _)).trans (add_le_add_left cost _)
  have r:=((measureReal_mono (μ:=μ) right).trans (measureReal_union_le _ _)).trans (add_le_add_left cost _)
  change |μ.real F-μ.real G|≤_
  exact abs_le.mpr ⟨by linarith only [r],by linarith only [l]⟩


def retained {n p:ℕ} (ν:ProbabilityMeasure ℝ) (c:ℝ) (x:Rows n p) (t:ℝ):ℝ:=
 (sample ν n).real {w|∀j:Fin p, x∉omittedColumn c j → |column (resample x w) j|≤t}

theorem denominator_error {k m p:ℕ}[NeZero (k+m)] (ν:ProbabilityMeasure ℝ) (x:Rows (k+m) p)
    (c t a:ℝ) {B L T σ:ℝ} (weights:weightClass ν B) (bn:0≤B) (sp:0<σ) (tp:0<T)
    (J:Fin p→Finset (Fin k)) (H:Fin p→Finset (Fin m)):
    let d:=firstFitHalf (k:=k) (m:=m) x
    let e:=secondFitHalf (k:=k) (m:=m) x
    let S:=keepColumns c x
    (∀j∈S,∀i,|t*d j i|≤L)→(∀j∈S,∀i,|t*e j i|≤L)→
    (∀j∈S,∀i∈J j,T*|d j i| *(2*B)≤π)→(∀j∈S,∀i∈H j,T*|e j i| *(2*B)≤π)→
    (∀j∈S,σ≤∑i∈J j,(d j i)^2)→(∀j∈S,σ≤∑i∈H j,(e j i)^2)→
    |retained ν c x t-linCDF ν c x t|≤
      2*∑j∈S,(fullHalfPrice B L T σ t a (d j) (e j)+fullHalfPrice B L T σ t (1-a) (e j) (d j)):=by
  intro d e S dl el dt et dv ev
  let N:=k+m
  let μ:=sample ν N
  let ρ:=(sample ν k).prod (sample ν m)
  let spl:=fittedSplit (α:=ℝ) k m
  let A:=fun (j:Fin p) (w:Vec k×Vec m)=>halfNumerator (d j) w.1+halfNumerator (e j) w.2
  let Q:=fun (j:Fin p) (w:Vec k×Vec m)=>halfEnergy (d j) w.1+halfEnergy (e j) w.2
  let F:Set (Vec k×Vec m):={w|∀j∈S,|A j w/sqrt (Q j w)|≤t}
  let G:Set (Vec k×Vec m):={w|∀j∈S,|A j w|≤t}
  have am(j):Measurable (A j):=by dsimp only [A,halfNumerator];fun_prop
  have qm(j):Measurable (Q j):=by dsimp only [Q,halfEnergy];fun_prop
  have fm:MeasurableSet F:=by dsimp only [F];simp only [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _=>measurableSet_le ((am j).div (Real.continuous_sqrt.measurable.comp (qm j))).abs measurable_const))
  have gm:MeasurableSet G:=by dsimp only [G];simp only [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>MeasurableSet.iInter (fun _=>measurableSet_le (am j).abs measurable_const))
  let scale:=fun _:Fin p=>(sqrt (N:ℝ))⁻¹
  have sn:0<sqrt (N:ℝ):=sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos (k+m)))
  have coord(w:Vec N)(j:Fin p):column (resample x w) j=A j (spl w)/sqrt (Q j (spl w)):=by
    have z:column (fun i j=>centeredDesign id x i j*w i) j=column (resample x w) j:=by
      apply Eq.trans _ (column_positive_scale (resample x w) scale j (inv_pos.mpr sn))
      congr 1;funext i j;dsimp [centeredDesign,resample,scale,N];ring
    rw [←z]
    simp only [column,Fin.sum_univ_add,halfNumerator,halfEnergy,A,Q,spl,fittedSplit,d,e,firstFitHalf,secondFitHalf,mul_pow]
  have lin(w:Vec N)(j:Fin p):(∑i,centeredDesign id x i j*w i)=A j (spl w):=by
    simp only [Fin.sum_univ_add,halfNumerator,A,spl,fittedSplit,d,e,firstFitHalf,secondFitHalf]
  have law:MeasurePreserving spl μ ρ:=fitted_split_preserving ν k m
  have left:retained ν c x t=ρ.real F:=by
    have same:{w:Vec N|∀j:Fin p,x∉omittedColumn c j → |column (resample x w) j|≤t}=spl ⁻¹' F:=by
      ext w;change (∀j:Fin p,_→_)↔∀j∈S,|A j (spl w)/sqrt (Q j (spl w))|≤t
      simp_rw [coord];simp [S,mem_keep]
    change μ.real _=ρ.real F;rw [same,law.measureReal_preimage fm.nullMeasurableSet]
  have right:linCDF ν c x t=ρ.real G:=by
    have same:{w:Vec N|∀j∈S,|(∑i,centeredDesign id x i j*w i)|≤t}=spl ⁻¹' G:=by ext w;change _↔∀j∈S,|A j (spl w)|≤t;simp_rw [lin];rfl
    change μ.real _=ρ.real G;rw [same,law.measureReal_preimage gm.nullMeasurableSet]
  rw [left,right]
  exact two_sided_linear_law ν d e S t a weights bn sp tp J H dl el dt et dv ev

theorem scatter {k m p:ℕ}[NeZero k][NeZero m][NeZero (k+m)][NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ) (x:Rows (k+m) p)
    {M κ K η B H₀ H V U B₂ B₃ c t:ℝ}(data:dataClass P M κ K)(weights:weightClass ν B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<K)(ep:0<η)(ho:1≤H₀)(loss:M/H₀^2≤1/8)(bp:0<B)(hn:0≤H)(vn:0≤V)(un:0≤U)
    (bal₁:k+m≤3*k) (bal₂:k+m≤3*m) (good:x∉bothHalfGramBad (k:=k) (m:=m) P H₀)
    (central:η≤gaussianMaxCDF A t):
    let N:=k+m;let D:=logSize N p;let q:=sqrt D/sqrt N
    let S:=keepColumns c x;let spl:=fittedSplit k m x
    let ok:=fun {h:ℕ} (v:Vec h)=>halfDesignOK D N B₂ B₃ U v
    q≤1→V*q≤1→ |t|≤H*sqrt D→
    (∀j∈S,|(∑i,x i j)/(N:ℝ)|≤V*q ∧ ok (firstFitHalf x j) ∧ ok (secondFitHalf x j))→
    |retained ν c x t-linCDF ν c x t|≤
      2*(nativeScatterMultiple B H₀ H V U B₂ B₃ K η*(fittedScatterHalf N p spl.1+fittedScatterHalf N p spl.2)):=by
  intro N D q S spl ok qu small tc design
  let L:=H*U
  let T₀:=2*B*(H₀+1)/π
  let T:=π*sqrt N/(2*B*(H₀+1))
  let E:=scatterCorrectionCap B L H B₂ B₃
  let G:=exp (((2:ℝ)^K-1)*(-log η))/normalTailConstant*(1+H)
  let C:=nativeScatterMultiple B H₀ H V U B₂ B₃ K η
  let Z:=fun j=>(∑i,x i j)/(N:ℝ)
  let J:=fun j=>boundedRows (fun i=>spl.1 i j) H₀
  let I:=fun j=>boundedRows (fun i=>spl.2 i j) H₀
  let d:=firstFitHalf (k:=k) (m:=m) x;let e:=secondFitHalf (k:=k) (m:=m) x
  have np:0<(N:ℝ):=Nat.cast_pos.mpr (NeZero.pos (k+m))
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (NeZero.pos p)
  have d1:1≤D:=logSize_ge_one ..;have dp:0<D:=zero_lt_one.trans_le d1
  have ln:0≤L:=mul_nonneg hn un
  have w1:1≤sqrt D:=by simpa only [sqrt_one] using sqrt_le_sqrt d1
  have hp:0<H₀+1:=by linarith only [ho]
  have tn:0≤T₀:=by dsimp only [T₀];positivity
  have tp:0<T:=by dsimp only [T];positivity
  have eq:1/T=T₀/sqrt N:=by dsimp only [T,T₀];field_simp
  have gn:0≤G:=by dsimp only [G];have z:=normalTailConstant_pos;positivity
  have ga:(p:ℝ)*exp (-(t^2)/2)≤G*sqrt D:=by
    apply (central_exponential_price P A data fac kp ep central).trans
    have b:1+|t|≤(1+H)*sqrt D:=by linarith only [tc,w1]
    exact (mul_le_mul_of_nonneg_left b (div_nonneg (exp_nonneg _) normalTailConstant_pos.le)).trans_eq (by ring)
  have nkm:(k:ℝ)+m=N:=by dsimp only [N];norm_cast
  have nmk:(m:ℝ)+k=N:=by rw [add_comm];exact nkm
  have hk:(k:ℝ)≤N:=by linarith only [nkm,Nat.cast_nonneg (α:=ℝ) m]
  have hm:(m:ℝ)≤N:=by linarith only [nkm,Nat.cast_nonneg (α:=ℝ) k]
  have mfrac:1-(k:ℝ)/N=(m:ℝ)/N:=by apply (eq_div_iff np.ne').mpr;field_simp [np.ne'];linarith only [nkm]
  have a0(j)(hj:j∈S):|Z j|≤V*q:=(design j hj).1
  have gram:=native_gram_frequency P x data ho loss bp bal₁ bal₂ good S (fun j hj=>(a0 j hj).trans small)
  have cap {h:ℕ} (f:Vec h)(dg:ok f)(i:Fin h):|t*f i|≤L:=by
    rw [abs_mul];apply (mul_le_mul_of_nonneg_right tc (abs_nonneg _)).trans
    rw [mul_assoc];exact mul_le_mul_of_nonneg_left (dg.2.2 i) hn
  have law:=denominator_error ν x c t ((k:ℝ)/N) weights bp.le (by norm_num:0<(1/6:ℝ)) tp J I
    (fun j hj=>cap (d j) (design j hj).2.1) (fun j hj=>cap (e j) (design j hj).2.2) gram.1 gram.2.1 gram.2.2.1 gram.2.2.2
  let mark:=fun {h:ℕ} (y:Rows h p) (j:Fin p)=>|WildTangentStrip.squareHalf N j y|+q*(1+(∑i,(y i j)^4)/N)
  have each(j:Fin p)(hj:j∈S):
      fullHalfPrice B L T (1/6) t (k/N) (d j) (e j)+fullHalfPrice B L T (1/6) t (1-k/N) (e j) (d j)≤
      C*(D/p)*(mark spl.1 j+mark spl.2 j):=by
    have dc:=scatter_correction_cap (d j) (e j) bp.le ln hn dp np nkm tc (design j hj).2.1 (design j hj).2.2
    have ec:=scatter_correction_cap (e j) (d j) bp.le ln hn dp np nmk tc (design j hj).2.2 (design j hj).2.1
    have one:=fitted_design_price (σ:=(1/6:ℝ)) (fun i=>spl.1 i j) (e j) np d1 hk vn hn tn pp qu (a0 j hj) tc ga eq.le dc
    have two:=fitted_design_price (σ:=(1/6:ℝ)) (fun i=>spl.2 i j) (d j) np d1 hm vn hn tn pp qu (a0 j hj) tc ga eq.le ec
    rw [mfrac,mul_add];exact add_le_add one two
  have nn(j:Fin p):0≤mark spl.1 j+mark spl.2 j:=by dsimp only [mark,q];positivity
  have c0:0≤C:=by dsimp only [C,nativeScatterMultiple,scatterPriceFactor,halfWidthCap,wideDrift];have pc:=normalTailConstant_pos;positivity
  apply law.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply (sum_le_sum each).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _=>nn j)) (mul_nonneg c0 (div_nonneg dp.le pp.le))).trans_eq
  simp only [sum_add_distrib,fittedScatterHalf,WildTangentStrip.squareHalf,mark,D,N,spl,q,C];ring

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 12. Transport of each crossing tilt through the reflections -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve)
variable {n p h:ℕ} {α:Type*} [MeasurableSpace α]

structure Charge (μ:Measure α) (f:α→ℝ) (b:ℝ) : Prop where
  meas : Measurable f
  nn : ∀x,0≤f x
  int : Integrable f μ
  est : (∫x,f x ∂μ)≤b

theorem Charge.add {μ:Measure α} {f g:α→ℝ} {b c:ℝ} (u:Charge μ f b) (v:Charge μ g c):
    Charge μ (fun x=>f x+g x) (b+c) :=
  ⟨u.meas.add v.meas,fun x=>add_nonneg (u.nn _) (v.nn _),u.int.add v.int,by
     rw [integral_add u.int v.int];exact add_le_add u.est v.est⟩
theorem Charge.mul {μ:Measure α} {f:α→ℝ} {b c:ℝ} (u:Charge μ f b) (cn:0≤c):
    Charge μ (fun x=>c*f x) (c*b) :=
  ⟨u.meas.const_mul _,fun x=>mul_nonneg cn (u.nn _),u.int.const_mul _,by
     rw [integral_const_mul];exact mul_le_mul_of_nonneg_left u.est cn⟩
theorem Charge.pull {μ ν:Measure α} {f:α→ℝ} {b:ℝ} (u:Charge ν f b) {F:α→α}
    (mp:MeasurePreserving F μ ν):Charge μ (fun x=>f (F x)) b := by
  refine ⟨u.meas.comp mp.measurable,fun x=>u.nn _,(mp.integrable_comp u.meas.aestronglyMeasurable).mpr u.int,?_⟩
  rw [←integral_map mp.measurable.aemeasurable u.meas.aestronglyMeasurable,mp.map_eq]
  exact u.est

theorem Charge.average {μ:Measure α} {f:Orient p→α→ℝ} {b:ℝ} (u:∀s,Charge μ (f s) b):
    Charge μ (fun x=>avg (fun s=>f s x)) b := by
  have m:Measurable (fun x=>∑s,f s x):=Finset.measurable_sum _ fun s _=>(u s).meas
  have i:Integrable (fun x=>∑s,f s x) μ:=integrable_finset_sum _ fun s _=>(u s).int
  refine ⟨m.div_const _,fun x=>div_nonneg (Finset.sum_nonneg fun s _=>(u s).nn _) (by positivity),i.div_const _,?_⟩
  unfold avg
  rw [integral_div,integral_finset_sum _ (fun s _=>(u s).int)]
  exact (avg_le (f:=fun s=>∫x,f s x ∂μ) (g:=fun _=>b) fun s=>(u s).est).trans_eq (avg_const p b)

theorem tilt_map {μ ν:Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F:α→α} (mp:MeasurePreserving F μ ν) {f:α→ℝ} (m:Measurable f) :
    MeasurePreserving F (μ.tilted (fun x=>f (F x))) (ν.tilted f) := by
  refine ⟨mp.measurable,?_⟩
  ext s hs
  rw [Measure.map_apply mp.measurable hs,tilted_apply,tilted_apply]
  have eq:(∫x,exp (f (F x)) ∂μ)=∫x,exp (f x) ∂ν:=by
    rw [←mp.map_eq];exact (integral_map mp.measurable.aemeasurable m.exp.aestronglyMeasurable).symm
  rw [eq,←mp.map_eq,setLIntegral_map hs (by fun_prop) mp.measurable]

def tiltedRows (P:ProbabilityMeasure (Vec p)) (h:ℕ) (a H:ℝ) (j:Fin p) :=
  (sample P h).tilted (fun x=>∑i,a*cut H (x i j))

theorem sign_tilt (s:Orient p) (P:ProbabilityMeasure (Vec p)) (h:ℕ) (a H:ℝ) (j:Fin p) :
    MeasurePreserving (rows s) (tiltedRows P h a H j) (tiltedRows (law s P) h (a*pm (s j)) H j):=by
  let f:=fun x:Rows h p=>∑i,a*pm (s j)*cut H (x i j)
  have m:Measurable f:=Finset.measurable_sum _ fun i _=>Measurable.const_mul
    ((cut_measurable _).comp ((measurable_pi_apply j).comp (measurable_pi_apply i))) _
  have eq:(fun x=>f (rows s x))=(fun x:Rows h p=>∑i,a*cut H (x i j)):=by
    funext x;apply Finset.sum_congr rfl;intro i _
    simp only [rows,reflect,cut_pm]
    cases b:s j <;> simp [pm,b]
  have law':=tilt_map (sample_law s P h) m
  rw [eq] at law'
  exact law'

theorem tilted_probability (P:ProbabilityMeasure (Vec p)) (h:ℕ) (a H:ℝ) (j:Fin p) (hp:0≤H) :
    IsProbabilityMeasure (tiltedRows P h a H j) := by
  let g:=fun x:Vec p=>a*cut H (x j)
  have m:Measurable g:=measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply _))
  have bd(y):|g y|≤|a| * H:=by dsimp only [g];rw [abs_mul];exact mul_le_mul_of_nonneg_left (abs_cut_cap hp _) (abs_nonneg _)
  have eq:tiltedRows P h a H j=sample (crossingRowLaw P hp (L:=|a| * H) (a:=a) le_rfl j) h:=sample_tilt_eq P g m bd h
  rw [eq];infer_instance

def chargeCost (B C M c κ K e:ℝ) := |oriented_prescribedLinearBound B C M c κ K e|

theorem tilted_width [NeZero h] [NeZero n] [NeZero p] (hn:h≤n)
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B c e C a:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<e) (eu:e<1) (cp:0<c) (ru:rate n p≤1)
    (j:Fin p) (cap:|a|≤gaussianSaddleCap e*sqrt (logSize n p)/sqrt n):
    Charge (tiltedRows P h a (c*sqrt n/sqrt (logSize n p)) j)
      (width n P A B C M c κ K e) (chargeCost B C M c κ K e*rate n p) := by
  let D:=logSize n p
  let H:=c*sqrt n/sqrt D
  let V:=gaussianSaddleCap e
  have vp:0≤V:=sqrt_nonneg _
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one ..)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have rn:0≤rate n p:=by rw [rate_sqrt_form];exact div_nonneg (mul_nonneg dp.le (sqrt_nonneg _)) (sqrt_nonneg _)
  unfold width
  apply Charge.average
  intro s
  apply Charge.pull _ (sign_tilt s P h a H j)
  have lim:|a*pm (s j)|≤V*sqrt D/sqrt n:=by rwa [abs_mul,pm_abs,mul_one]
  have lim':|a*pm (s j)| * H≤c*V:=by
    apply (mul_le_mul_of_nonneg_right lim (by dsimp [H];positivity :0≤H)).trans_eq
    have sd:=sqrt_pos.mpr dp;have sn:=sqrt_pos.mpr np;dsimp only [H];field_simp;ring
  have src:=oriented_all_linear_half_width_mean (L₀:=0) (V₀:=0) (C:=C) hn (law s P) ν (factor s A)
    (rotated s P data) wgt bn (factor_ok s fac) kp Kp ep eu cp vp j ru kp le_rfl lim lim'
  refine ⟨(oriented_all_linear_half_width_measurable (n:=n) (h:=h) (law s P) (factor s A)
      B C M 0 c 0 κ K κ e).const_mul _,
    fun x=>mul_nonneg rn (oriented_all_linear_half_width_nonneg _ _ bn kp kp x),
    src.1.const_mul _,?_⟩
  unfold oriented_prescribedLinearWidth
  rw [integral_const_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (src.2.trans (le_abs_self _)) rn

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 13. Restoring all omitted coordinates at expected cost proportional to r squared -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve)
variable {n p:ℕ}
def negs (p:ℕ) : Orient p := fun _=>false

theorem flipped (x:Rows n p) (w:Vec n) (j:Fin p) :
    column (resample (rows (negs p) x) w) j= -column (resample x w) j := by
  have e:resample (rows (negs p) x) w= -resample x w:=by
    funext i j
    simp only [resample,rows,reflect,negs,pm,Bool.false_eq_true,if_false,neg_one_mul,
      Finset.sum_neg_distrib,Pi.neg_apply];ring
  rw [e];simp only [column,Pi.neg_apply,neg_sq,Finset.sum_neg_distrib,neg_div]

def actual (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) : ℝ :=
  (sample ν n).real {w | ∀j,|column (resample x w) j|≤t}
def missed (ν:ProbabilityMeasure ℝ) (c q:ℝ) (x:Rows n p) : ℝ :=
  (sample ν n).real (Prod.mk x ⁻¹' fittedOmitted c (fun _=>q) (fun _=>q))

theorem restore (ν:ProbabilityMeasure ℝ) (c q:ℝ) (x:Rows n p) {t:ℝ} (qt:q≤t) :
    |actual ν x t-retained ν c x t|≤missed ν c q x+missed ν c q (rows (negs p) x) := by
  let E:=fittedOmitted (n:=n) (p:=p) c (fun _=>q) (fun _=>q)
  let F:Set (Vec n):={w | ∀j,|column (resample x w) j|≤t}
  let R:Set (Vec n):={w | ∀j,x∉omittedColumn c j → |column (resample x w) j|≤t}
  have fm:MeasurableSet F:=by
    dsimp only [F];rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j=>measurableSet_le (by unfold column resample;fun_prop) measurable_const
  have sub:F⊆R:=fun _ a j _=>a j
  have bad:R\F⊆(Prod.mk x ⁻¹' E) ∪ (Prod.mk (rows (negs p) x) ⁻¹' E):=by
    rintro w ⟨r,f⟩
    obtain ⟨j,hj⟩:∃j,t < |column (resample x w) j|:=by by_contra! a;exact f a
    have om:x∈omittedColumn c j:=by by_contra z;exact not_le.mpr hj (r j z)
    rcases lt_abs.mp hj with h|h
    · left;exact ⟨j,om,(min_le_left q q).trans (qt.trans h.le)⟩
    · right
      have om':rows (negs p) x∈omittedColumn c j:=(omitted_iff _ _ _ _ _ _ _).mpr om
      exact ⟨j,om',(min_le_left q q).trans ((qt.trans h.le).trans_eq (flipped x w j).symm)⟩
  change |(sample ν n).real F-(sample ν n).real R|≤_
  rw [abs_sub_comm,←measureReal_diff sub fm,abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono bad).trans (measureReal_union_le ..)

theorem missed_charge (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (c q:ℝ):
    Charge (sample P n) (missed ν c q)
      (((sample P n).prod (sample ν n)).real (fittedOmitted c (fun _=>q) (fun _=>q))) := by
  let μ:=sample P n;let ρ:=sample ν n
  let H:=fittedOmitted (n:=n) (p:=p) c (fun _=>q) (fun _=>q)
  have hm:MeasurableSet H:=by
    unfold H fittedOmitted;rw [Set.setOf_exists]
    refine MeasurableSet.iUnion fun j=>
       MeasurableSet.inter ((omittedColumn_measurable c j).preimage measurable_fst)
         (measurableSet_le (measurable_const (a:=min q q)) (show Measurable (fun z:Rows n p×Vec n=>column (resample z.1 z.2) j) from ?_))
    unfold resample column;fun_prop
  have gm:Measurable (missed (n:=n) (p:=p) ν c q):=(measurable_measure_prodMk_left (ν:=ρ) hm).ennreal_toReal
  refine ⟨gm,fun _=>measureReal_nonneg,(integrable_const (μ:=μ) (1:ℝ)).mono' gm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤missed ν c q x from measureReal_nonneg)];exact measureReal_le_one),?_⟩
  apply le_of_eq
  unfold missed Measure.real
  rw [Measure.prod_apply hm,integral_toReal (measurable_measure_prodMk_left (ν:=ρ) hm).aemeasurable
      (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)]

theorem positive_rate (n p:ℕ) [NeZero n] [NeZero p] : 0<rate n p :=
  div_pos (rpow_pos_of_pos (zero_lt_one.trans_le (logSize_ge_one n p)) _)
    (sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos n)))

theorem removed {M κ K B c e:ℝ} (cp:0<c) (cu:c≤1/2) (kp:0<K) (ep:0<e) (eu:e<1):
    ∃U:ℝ,0≤U ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
      (A:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→weightClass ν B→
      (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)→
      ∃Z:Rows n p→ℝ, Charge (sample P n) Z (U*(rate n p)^2) ∧
      ∀x t,curve A t∈Icc (2*e) (1-2*e)→ |actual ν x t-retained ν c x t|≤Z x:=by
  obtain ⟨U,un,b⟩:=ordinary_fitted_central_deletion (M:=M) (κ:=κ) (B:=B) cp cu kp ep
  refine ⟨2*U,by positivity,?_⟩
  intro n p _ _ P ν A data wgt fac
  let S:=negs p
  let G:=factor S A
  let q:=max (quantile (gaussianMaxCDF A) e) (quantile (gaussianMaxCDF G) e)
  have ca:= (gaussian_central_threshold A ep eu).1.trans (WildWinnerShift.maxcdf_monotone A (le_max_left _ (quantile (gaussianMaxCDF G) e)))
  have cg:= (gaussian_central_threshold G ep eu).1.trans (WildWinnerShift.maxcdf_monotone G (le_max_right (quantile (gaussianMaxCDF A) e) _))
  have v:= (missed_charge (n:=n) P ν c q).add ((missed_charge (n:=n) (law S P) ν c q).pull (sample_law S P n))
  have da:=(b n p P ν A data wgt fac (fun _=>q) (fun _=>q) (fun _=>⟨ca,ca⟩)).1
  have dg:=(b n p (law S P) ν G (rotated S P data) wgt (factor_ok S fac) (fun _=>q) (fun _=>q) (fun _=>⟨cg,cg⟩)).1
  refine ⟨_,⟨v.meas,v.nn,v.int,v.est.trans ((add_le_add da dg).trans ?_)⟩,?_⟩
  · have z:=mul_le_mul_of_nonneg_left (min_le_right 1 (rate n p ^ 2)) un
    linarith only [z]
  · intro x t tc
    have t₁:=(Move.central_abs A (by positivity) tc).1
    have t₂:=(central S A (by positivity) tc).1
    rw [mul_div_cancel_left₀ e (by norm_num: (2:ℝ)≠0)] at t₁ t₂
    exact restore ν c q x (max_le ((gaussian_central_threshold A ep eu).2 _ t₁) ((gaussian_central_threshold G ep eu).2 _ t₂))

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 14. Adding the linear and nonlinear contributions -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve)
variable {n p h:ℕ}
def scatterFactor (M c B K e:ℝ):ℝ:=
  let V:=centerBandConstant M 0 c 0
  2*|nativeScatterMultiple B (gramRowClip M) (gaussianSaddleCap e) V (c+V)
     (designCenteredCap M c V) (designCubeCap M V) K e|
def total (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (B C M c κ K e:ℝ) (x:Rows h p) : ℝ :=
  width n P A B C M c κ K e x + scatterFactor M c B K e*fittedScatterHalf n p x
def WCost (B C M c κ K e:ℝ) :=
  let V:=gaussianSaddleCap e
  chargeCost B C M c κ K e+scatterFactor M c B K e*|fittedScatterPrice M (c*V) V|

def tiltedScale (n p:ℕ) (c:ℝ):=c*sqrt n/sqrt (logSize n p)
def valid {n p h:ℕ} (P:ProbabilityMeasure (Vec p)) (c e D:ℝ) (f:Rows h p→ℝ):Prop :=
  Charge (sample P h) f (D*rate n p) ∧
  ∀j:Fin p,∀a:ℝ, |a|≤gaussianSaddleCap e*sqrt (logSize n p)/sqrt n →
      Charge (tiltedRows P h a (tiltedScale n p c) j) f (D*rate n p)

theorem total_charge [NeZero h] [NeZero n] [NeZero p] (hn:h≤n) (nh:n≤3*h)
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B c e C:ℝ} (data:dataClass P M κ K) (wgt:weightClass ν B) (bn:0≤B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (kp:0<κ) (Kp:0<K) (ep:0<e) (eu:e<1) (cp:0<c) (ru:rate n p≤1) :
    valid (n:=n) (h:=h) P c e (WCost B C M c κ K e) (total n P A B C M c κ K e) := by
  let V:=gaussianSaddleCap e;let D:=logSize n p;let H:=tiltedScale n p c
  have vp:0≤V:=sqrt_nonneg _
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one ..)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have hp:0≤H:=by change 0≤c*sqrt n/sqrt D;positivity
  have both(j:Fin p)(a:ℝ)(cap:|a|≤V*sqrt D/sqrt n):
      Charge (tiltedRows P h a H j) (total n P A B C M c κ K e) (WCost B C M c κ K e*rate n p):=by
    have w:=tilted_width (C:=C) hn P ν A data wgt bn fac kp Kp ep eu cp ru j cap
    have ac:|a| *H≤c*V:=by
      apply (mul_le_mul_of_nonneg_right cap hp).trans_eq
      have sd:=sqrt_pos.mpr dp;have sn:=sqrt_pos.mpr np;change _*(c*sqrt n/sqrt D)=_;field_simp;ring
    have q:=fitted_scatter_half_mean P data hp ac j hn nh vp (by rwa [←mul_div_assoc])
    have z:Charge (tiltedRows P h a H j) (fittedScatterHalf n p) (|fittedScatterPrice M (c*V) V| *rate n p):=
      ⟨fitted_scatter_half_measurable,fitted_scatter_half_nonneg,q.1,
       q.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (positive_rate n p).le)⟩
    have sn:0≤scatterFactor M c B K e:=by unfold scatterFactor;positivity
    unfold WCost;dsimp only;rw [add_mul,mul_assoc]
    exact w.add (z.mul sn)
  refine ⟨?_,both⟩
  have t:=both 0 0 (by rw [abs_zero];positivity)
  simp only [tiltedRows,zero_mul,Finset.sum_const_zero] at t
  rw [show (sample P h).tilted (fun _=>0)=sample P h from tilted_zero _] at t
  exact t

theorem nonneg_center [NeZero p] {A:Matrix (Fin p) (Fin p) ℝ} {e t:ℝ}
    (ep:0<e) (tc:curve A t∈Icc e (1-e)) : 0≤t:=by
  by_contra! nt
  have z:curve A t=0:=by
    rw [cube_eq];unfold maskCDF
    have u:{g | ∀j∈(univ:Finset (Fin p)),modulus (WildCountSupport.PopulationAssembly.correlatedObservation A) g j≤t}=∅:=by
      ext g;apply iff_false_intro;intro h;exact not_le.mpr nt ((abs_nonneg _).trans (h 0 (Finset.mem_univ _)))
    rw [u,measureReal_empty]
  exact not_le.mpr ep (tc.1.trans z.le)

theorem scatter_bound {k l:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p]
    (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ) (A:Matrix (Fin p) (Fin p) ℝ)
    {M κ K B c e:ℝ} (data:dataClass P M κ K) (wt:weightClass ν B) (Bp:0<B)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (Kp:0<K) (ep:0<e) (eu:e<1) (cp:0<c) (mn:0≤M) (bal₁:k+l≤3*k) (bal₂:k+l≤3*l)
    (small:rate (k+l) p<scatterThreshold M c)
    (x:Rows (k+l) p) (good:x∉scalarFitDesignBad (k:=k) (l:=l) M c ∪ bothHalfGramBad P (gramRowClip M))
    (t:ℝ) (ct:gaussianMaxCDF A t∈Icc e (1-e)) :
    |retained ν c x t-linCDF ν c x t| ≤
    scatterFactor M c B K e*(fittedScatterHalf (k+l) p (halves k l x).1+fittedScatterHalf (k+l) p (halves k l x).2):=by
  let V:=centerBandConstant M 0 c 0
  let G:=gaussianSaddleCap e
  obtain ⟨_,h1,loss,par⟩:=native_fit_threshold mn cp
  obtain ⟨_,_,qu,vq⟩:=par small
  have ex:x∉scalarFitDesignBad (k:=k) (l:=l) M c:=fun h=>good (Or.inl h)
  have f:x∉bothHalfGramBad (k:=k) (m:=l) P (gramRowClip M):=fun h=>good (Or.inr h)
  have tc:|t|≤G*sqrt (logSize (k+l) p):=gaussian_central_absolute P A data fac ep eu ct
  have vn:0≤V:=by dsimp only [V,centerBandConstant,uniformOrderConstant];positivity
  have b:=scatter P ν A x data wt fac Kp ep h1 loss Bp (sqrt_nonneg _) vn (add_nonneg cp.le vn) bal₁ bal₂ f ct.1 qu vq tc (fun j ret=>good_scalar_design x ex j ret)
  have q:=add_nonneg (fitted_scatter_half_nonneg (n:=k+l) (halves k l x).1) (fitted_scatter_half_nonneg (n:=k+l) (halves k l x).2)
  apply b.trans
  unfold scatterFactor;dsimp only;rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) q) (by norm_num)

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 15. Simultaneous estimates for the actual fitted CDF -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve)

theorem band {M κ K B e c:ℝ} (mn:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<B)
    (ep:0<e) (eu:e<1) (cp:0<c) (cu:c≤1/2) :
    ∃ δ C D T:ℝ,0<δ ∧ 0<C ∧ 0≤D ∧ 0<T ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→weightClass ν B→
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)→
    rate (k+l) p<δ →
    let n:=k+l; let r:=rate n p
    ∃ (E:Set (Rows n p)) (f:Rows k p→ℝ) (g:Rows l p→ℝ),
      (sample P n).real E ≤ C*r ∧ valid (n:=n) P c e D f ∧ valid (n:=n) P c e D g ∧
      ∀x∉E,∀t,curve A t∈Icc (2*e) (1-2*e) →
        |actual ν x t-curve A t| ≤ f (halves k l x).1+g (halves k l x).2+T*r := by
  let U:=saddleEnergyConstant (e/2) κ
  let S:=maskCost K e
  have un:0≤U:=by dsimp only [U,saddleEnergyConstant];positivity
  obtain ⟨C,A₁,δ₁,Cp,Ap,d1,d1u,ex⟩:=original_linear_band_exception (M:=M) (K:=K) kp cp (cu.trans (by norm_num)) bp.le un
  obtain ⟨δ₂,d2,window⟩:=linear_jitter_window (C:=C) (B:=B) (κ:=κ) (K:=K) ep
  obtain ⟨A₂,A₂n,del⟩:=removed (M:=M) (κ:=κ) (B:=B) cp cu Kp ep eu
  obtain ⟨d3,h1,_,params⟩:=native_fit_threshold mn cp
  let A₃:=S*deletionConstant M c
  let T:=truncCost K e+3
  let D:=WCost B C M c κ K e
  have dn:0≤D:=by dsimp only [D,WCost,scatterFactor,chargeCost];positivity
  have tp:0<T:=by dsimp only [T,truncCost];positivity
  refine ⟨min δ₁ (min δ₂ (scatterThreshold M c)),A₁+22+|A₃|+A₂,D,T,
    lt_min d1 (lt_min d2 d3),by positivity,dn,tp,?_⟩
  intro k l p _ _ _ _ bal₁ bal₂ P ν A data wt fac small n r
  obtain ⟨sm1,sm⟩:=lt_min_iff.mp small
  obtain ⟨sm2,sm3⟩:=lt_min_iff.mp sm
  have rp:0<r:=positive_rate n p
  obtain ⟨ru,small',_,_⟩:=params sm3
  obtain ⟨s1,s2,s3⟩:=window r rp.le sm2.le
  let E:=originalLinearBandBad (n:=n) (p:=p) M κ B c C U
  let F:=scalarFitDesignBad (k:=k) (l:=l) (p:=p) M c ∪ bothHalfGramBad P (gramRowClip M)
  let G:Set (Rows n p):={x|r≤supportPrice c S x}
  obtain ⟨z,zi,zm⟩:=del n p P ν A data wt fac
  let Z:Set (Rows n p):={x|r≤z x}
  let μ:=sample P n
  have pe:μ.real E≤A₁*r:=ex n p P data sm1.le
  have pf:μ.real F≤22*r:=by
    have b:=scalar_and_gram_exception P data cp (cu.trans (by norm_num)) h1 bal₁ bal₂ ru small'
    exact b.trans (mul_le_mul_of_nonneg_left (by nlinarith only [show r≤1 from ru,rp]) (by norm_num))
  have pg:μ.real G≤|A₃| *r:=(support_price_exception P data cp cu (show 0≤S from exp_nonneg _) ru).trans
    (mul_le_mul_of_nonneg_right (le_abs_self A₃) rp.le)
  have pz:μ.real Z≤A₂*r:=by
    apply le_of_mul_le_mul_left _ rp
    exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ zi.nn) zi.int r).trans (zi.est.trans_eq (by dsimp only [r];ring))
  let w:=fun {h:ℕ}=>total (h:=h) n P A B C M c κ K e
  refine ⟨E∪F∪G∪Z,w,w,?_,total_charge (by omega) bal₁ P ν A data wt bp.le fac kp Kp ep eu cp ru,
      total_charge (by omega) bal₂ P ν A data wt bp.le fac kp Kp ep eu cp ru,?_⟩
  · have v:=((measureReal_union_le E F (μ:=μ)).trans (add_le_add pe pf))
    have u:=((measureReal_union_le (E∪F) G (μ:=μ)).trans (add_le_add v pg))
    exact ((measureReal_union_le (E∪F∪G) Z (μ:=μ)).trans (add_le_add u pz)).trans_eq (by ring)
  · intro x good t tc
    have ge:x∉E:=fun h=>good (Or.inl (Or.inl (Or.inl h)))
    have gf:x∉F:=fun h=>good (Or.inl (Or.inl (Or.inr h)))
    have gg:supportPrice c S x≤r:=(not_le.mp (fun h=>good (Or.inl (Or.inr h)) : ¬r≤supportPrice c S x)).le
    have gz:z x≤r:=(not_le.mp (fun h=>good (Or.inr h) : ¬r≤z x)).le
    have ht:=nonneg_center (by positivity) tc
    have ce:gaussianMaxCDF A t∈Icc e (1-e):=by
      simpa only [mul_div_cancel_left₀ e (by norm_num : (2:ℝ)≠0)] using Move.central_abs A (by positivity) tc
    have cs(s:Orient p):gaussianMaxCDF (factor s A) t∈Icc e (1-e):=by
      simpa only [mul_div_cancel_left₀ e (by norm_num : (2:ℝ)≠0)] using central s A (by positivity) tc
    have b:=linear_bound P ν A data wt bp.le fac kp Kp ep eu cp Cp.le ru s1 s2 s3 x t ht cs ce.1 ge
    have d:=scatter_bound P ν A data wt bp fac Kp ep eu cp mn bal₁ bal₂ sm3 x gf t ce
    apply (abs_sub_le _ (retained ν c x t) _).trans
    apply (add_le_add ((zm x t tc).trans gz) ((abs_sub_le _ (linCDF ν c x t) _).trans (add_le_add d b))).trans
    dsimp only [w,total,T,S,n,r] at *
    linarith only [gg]

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 16. A dimension-dependent inverse modulus for Gaussian cubes -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open WildWinnerShift
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
open SelfNormalized.WildCube (curve)
open SelfNormalized.WildCube.Replica (stack stack_gaussian)
variable {p:ℕ}

def padded (A : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin (p+p)) (Fin (p+p)) ℝ :=
  Fin.append (fun i => Fin.append (A i) (0 : Vec p)) (fun i => Fin.append (-A i) (0 : Vec p))

theorem padded_unit (A : Matrix (Fin p) (Fin p) ℝ) (diag:∀j,(∑i,A j i*A j i)=1) :
    ∀j,(∑i,padded A j i*padded A j i)=1:=by
  intro j
  induction j using Fin.addCases <;> simp only [padded,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,Pi.neg_apply,neg_mul_neg,zero_mul,Finset.sum_const_zero,add_zero,diag]

theorem padded_law (A : Matrix (Fin p) (Fin p) ℝ) (u:ℝ):
    gaussianMaxCDF (padded A) u=curve A u:=by
  let E:=Move.upper (padded A) u
  let F:=Move.upper A u ∩ (fun g:Vec p=>-g) ⁻¹' Move.upper A u
  let μ:=standardArray p
  letI:IsProbabilityMeasure μ:=Measure.pi.instIsProbabilityMeasure _
  have law:MeasurePreserving (stack (p:=p)) (μ.prod μ) (standardArray (p+p)):=stack_gaussian _
  have pair:stack ⁻¹' E = F ×ˢ (Set.univ:Set (Vec p)):=by
    ext z
    change (∀j,correlatedObservation (padded A) (stack z) j≤u) ↔ _ ∧ z.2∈Set.univ
    rw [and_iff_left (Set.mem_univ _)]
    change _ ↔ (∀j,correlatedObservation A z.1 j≤u) ∧ ∀j,correlatedObservation A (-z.1) j≤u
    have left(j):correlatedObservation (padded A) (stack z) (Fin.castAdd p j)=correlatedObservation A z.1 j:=by
      simp only [correlatedObservation,padded,stack,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,Pi.neg_apply,neg_mul,mul_neg,zero_mul,Finset.sum_const_zero,add_zero]
    have right(j):correlatedObservation (padded A) (stack z) (Fin.natAdd p j)=correlatedObservation A (-z.1) j:=by
      simp only [correlatedObservation,padded,stack,Fin.sum_univ_add,Fin.append_left,Fin.append_right,Pi.zero_apply,Pi.neg_apply,neg_mul,mul_neg,zero_mul,Finset.sum_const_zero,add_zero]
    constructor
    · exact fun h=>⟨fun j=>(left j).symm.trans_le (h _),fun j=>(right j).symm.trans_le (h _)⟩
    · rintro ⟨a,b⟩ j
      induction j using Fin.addCases with
      | left i=>exact (left i).trans_le (a i)
      | right i=>exact (right i).trans_le (b i)
  rw [Move.absolute_cdf]
  change (standardArray (p+p)).real E=μ.real F
  rw [←law.measureReal_preimage (Move.upper_m _ _).nullMeasurableSet,pair]
  simp [Measure.real]

theorem inverse {K η:ℝ} (Kp:0<K) (ep:0<η) (eu:η<1/2):
    ∃ C:ℝ,0<C ∧ ∀ (p:ℕ) [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ) {M κ:ℝ} (_data:dataClass P M κ K)
      (_fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
      {s t:ℝ}, s≤t → curve A s∈Icc η (1-η) → curve A t∈Icc η (1-η) →
      sqrt (1+log (p:ℝ))*(t-s)≤C*(curve A t-curve A s):=by
  let e:=η/2
  have e0:0<e:=by dsimp [e];linarith
  have e1:e<1:=by dsimp [e];linarith
  have te:=tendsto_cdf_atBot (gaussianReal 0 1)
  obtain ⟨b,hb⟩:=(te.eventually (eventually_lt_nhds e0)).exists
  let L:=exp (((2:ℝ)^K-1)*(-log e))
  let H:=2*L/e
  let B:=|b|
  let W:=H+(1+B)*(H+2*B+1)
  let N:=sqrt (2+|log (L/normalTailConstant)|)
  have Lp:0<L:=exp_pos _
  have Hp:0<H:=by dsimp only [H];positivity
  have Bn:0≤B:=abs_nonneg _
  have Wp:0<W:=by dsimp only [W];positivity
  have Np:0<N:=Real.sqrt_pos.mpr (by positivity)
  refine ⟨N*(W*exp W/e),by positivity,?_⟩
  intro p _ P A M κ data fac s t st sl tu
  let F:=curve A
  have hq(u):F u≤gaussianMaxCDF A u:=by
    letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
    dsimp only [F];rw [Move.absolute_cdf];exact measureReal_mono Set.inter_subset_left
  have tu':gaussianMaxCDF A t≤1-e:=(Move.central_abs A ep tu).2
  let q:=quantile (gaussianMaxCDF A) e
  have qm:=gaussian_central_threshold A e0 e1
  have fq:gaussianMaxCDF A q=e:=gaussian_quantile_exact P A data fac e0 e1
  have qs:q≤s:=qm.2 _ ((show e≤η by dsimp [e];linarith).trans (sl.1.trans (hq s)))
  have qt:=qs.trans st
  have diag(j):(∑i,A j i*A j i)=1:=(fac j j).trans ((gaussian_class_from_data P data).1 j).2
  have qlo:-B≤q:=by
    have one: e≤(gaussianReal 0 1).real (Iic q):=fq.symm.le.trans (gaussian_max_marginal_tail A diag q).1
    have c:(gaussianReal 0 1).real (Iic b)<e:=by simpa only [cdf_eq_real] using hb
    have qb:b≤q:=le_of_not_ge (fun h=>not_le_of_gt c (one.trans (measureReal_mono (Iic_subset_Iic.mpr h))))
    exact (neg_abs_le b).trans qb
  have tailq:(p:ℝ)*normalTail q≤L:=central_gaussian_tail_budget P A data fac Kp e0 qm.1
  have tailt:e≤(p:ℝ)*normalTail t:=(by linarith only [tu']:e≤1-gaussianMaxCDF A t).trans (gaussian_max_marginal_tail A diag t).2
  let delta:=(t^2-q^2)/2
  have mult:exp delta*((p:ℝ)*normalTail t)≤(p:ℝ)*normalTail q:=by
    have g:=mul_le_mul_of_nonneg_left (tail_ratio_squared qt) (Nat.cast_nonneg p)
    dsimp only [delta];convert g using 1;ring
  have ratio:=((mul_le_mul_of_nonneg_left tailt (exp_nonneg delta)).trans mult).trans tailq
  have diff:t^2-q^2≤H:=by
    have d:=Real.add_one_le_exp delta
    have r:exp delta≤L/e:=(le_div_iff₀ e0).mpr ratio
    dsimp only [delta] at d r
    dsimp only [H];rw [mul_div_assoc];linarith only [d,r]
  have w:=square_gap_window qt qlo Bn Hp.le diff
  change (t-q)*(1+max 0 t)≤W at w
  have tw:(t-q)*max 0 t≤W:=by linarith only [w,mul_add (t-q) 1 (max 0 t),mul_one (t-q),qt]
  have expcap:=exp_le_exp.mpr tw
  have fns:0≤F t-F s:=sub_nonneg.mpr (SelfNormalized.WildCube.curve_mono A st)
  have bound:=gaussian_secant_lower (padded A) (padded_unit A diag) qs st
  simp only [padded_law] at bound
  have num:=mul_le_mul_of_nonneg_left bound (show 0≤1+max 0 t by positivity)
  have scale:(1+max 0 t)*(t-s)*e≤(W*exp W)*(F t-F s):=by
    have ds:e≤F s-F q:=by
      have fl: F q≤e := (hq q).trans_eq fq
      have lo:η≤F s:=sl.1
      dsimp only [e] at *;linarith only [lo,fl]
    have lhs:=mul_le_mul_of_nonneg_left ds (mul_nonneg (by positivity:0≤1+max 0 t) (sub_nonneg.mpr st))
    have rhs:=mul_le_mul_of_nonneg_right (mul_le_mul w expcap (exp_pos _).le Wp.le) fns
    dsimp only [F] at *
    linarith only [lhs,num,rhs,show (1+max 0 t)*((t-s)*(curve A s-curve A q))=(1+max 0 t)*(t-s)*(curve A s-curve A q) by ring,show (1+max 0 t)*((t-q)*exp ((t-q)*max 0 t)*(curve A t-curve A s))=(t-q)*(1+max 0 t)*exp ((t-q)*max 0 t)*(curve A t-curve A s) by ring]
  have rt: (p:ℝ)*normalTail t≤L:=by
    exact (mul_le_mul_of_nonneg_left (measureReal_mono (μ:=gaussianReal 0 1) (Ioi_subset_Ioi qt)) (Nat.cast_nonneg p)).trans tailq
  have root:=central_dimension_factor Lp rt
  have slope: (1+max 0 t)*(t-s)≤(W*exp W/e)*(F t-F s):= by
    apply ((le_div_iff₀ e0).mpr scale).trans_eq;ring
  calc _ ≤ (N*(1+max 0 t))*(t-s):=mul_le_mul_of_nonneg_right root (sub_nonneg.mpr st)
       _ = N*((1+max 0 t)*(t-s)):=by ring
       _ ≤ _ := (mul_le_mul_of_nonneg_left slope Np.le).trans_eq (by ring)

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 17. Probability of a strip with a random width -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve fitted wildCDF)
variable {p n k l:ℕ}
theorem actual_eq [NeZero p] (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) :
    wildCDF ν t x=actual ν x t := by
  change (sample ν n).real {w|SelfNormalized.Experiments.maximum .absolute (resample x w) ≤ t}=_
  unfold actual
  congr 1;ext w;exact SelfNormalized.Experiments.maximum_le_iff _ _ _

theorem Charge.comp {α β:Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ:Measure α} {ν:Measure β} {f:β→ℝ} {b:ℝ} (u:Charge ν f b) {F:α→β}
    (mp:MeasurePreserving F μ ν):Charge μ (fun x=>f (F x)) b := by
  refine ⟨u.meas.comp mp.measurable,fun x=>u.nn _,(mp.integrable_comp u.meas.aestronglyMeasurable).mpr u.int,?_⟩
  rw [←integral_map mp.measurable.aemeasurable u.meas.aestronglyMeasurable,mp.map_eq]
  exact u.est
theorem Charge.shift {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} {b c:ℝ} (u:Charge μ f b) (cn:0≤c):
    Charge μ (fun x=>f x+c) (b+c) :=
  u.add (g:=fun _=>c) ⟨measurable_const,fun _=>cn,integrable_const _,by simp⟩
theorem Charge.large {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
    {f:α→ℝ} {b q:ℝ} (u:Charge μ f b) (qp:0<q):
    μ.real {x|q≤f x}≤b/q := by
  apply (le_div_iff₀ qp).mpr
  rw [mul_comm];exact (mul_meas_ge_le_integral_of_nonneg (ae_of_all _ u.nn) u.int q).trans u.est

def size (T:ℝ) (f:Rows k p→ℝ) (g:Rows l p→ℝ) (x:Rows (k+l) p) :=
  f (halves k l x).1+g (halves k l x).2+T*rate (k+l) p

theorem size_charge [NeZero (k+l)] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    {f:Rows k p→ℝ} {g:Rows l p→ℝ} {c e D T:ℝ}
    (f₀:valid (n:=k+l) P c e D f) (g₀:valid (n:=k+l) P c e D g) (tn:0≤T):
    Charge (sample P (k+l)) (size T f g) ((2*D+T)*rate (k+l) p) := by
  have h:=iid_halves_preserving P k l
  have h₁:MeasurePreserving Prod.fst ((sample P k).prod (sample P l)) (sample P k):=
    ⟨measurable_fst,by simp⟩
  have h₂:MeasurePreserving Prod.snd ((sample P k).prod (sample P l)) (sample P l):=
    ⟨measurable_snd,by simp⟩
  have z:=((f₀.1.comp (h₁.comp h)).add (g₀.1.comp (h₂.comp h))).shift
    (mul_nonneg tn (positive_rate (k+l) p).le)
  rw [show (2*D+T)*rate (k+l) p=D*rate (k+l) p+D*rate (k+l) p+T*rate (k+l) p by ring]
  exact z

def rootDim (p:ℕ):=sqrt (1+log (p:ℝ))
theorem root_pos (p:ℕ):0<rootDim p:=by
  unfold rootDim;have h:=log_natCast_nonneg p;positivity
theorem root_comparison (p:ℕ):1+sqrt (2*log p)≤3*rootDim p:=by
  have h:=log_natCast_nonneg p
  have b:1≤rootDim p:=by simpa only [sqrt_one,rootDim] using sqrt_le_sqrt (show (1:ℝ)≤1+log p by linarith)
  have d: sqrt (2*log p)≤2*rootDim p:=by
    apply (sqrt_le_iff.mpr ⟨by linarith,?_⟩)
    rw [mul_pow,rootDim,sq_sqrt (by positivity)];linarith
  linarith

theorem strip_cost {M K e c:ℝ} (mn:0≤M) (Kp:0<K) (ep:0<e) (eu:e<1) (cp:0<c) :
    ∃C:ℝ,0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) {κ:ℝ}
    (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ K → (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀{s D T J:ℝ},gaussianMaxCDF A s∈Icc e (1-e) → 0≤D→0≤T→0<J→
    ∀(f:Rows k p→ℝ) (g:Rows l p→ℝ),valid (n:=k+l) P c e D f→valid (n:=k+l) P c e D g→
    (sample P (k+l)).real {x|rootDim p* |score x-s|≤J*size T f g x} ≤
      C*(3*J*(2*D+T)+1)*rate (k+l) p:=by
  obtain ⟨C,cp',cross⟩:=central_max_crossing_at_fitted_cut mn Kp ep eu cp
  refine ⟨C,cp',?_⟩
  intro k l p _ _ _ _ b₁ b₂ P κ A data fac s D T J cent dn tn jp f g hf hg
  let n:=k+l;let r:=rate n p;let u:=J/rootDim p
  let d:=u*((2*D+T)*r)
  have rp:0<r:=positive_rate n p
  have zp:=root_pos p
  have up:0<u:=div_pos jp zp
  have nn:0≤d:=by dsimp only [d];positivity
  let f':=fun x=>u*(f x+T*r)
  let g':=fun x=>u*g x
  have v:= (hf.1.shift (mul_nonneg tn rp.le)).mul up.le
  have w:=hg.1.mul up.le
  have eq:u*(D*r+T*r)+u*(D*r)=d:=by dsimp only [d];ring
  have c₀:=cross b₁ b₂ P A data fac cent.1 cent.2 nn f' g' v.meas w.meas v.nn w.nn
    v.int w.int ((add_le_add v.est w.est).trans_eq eq)
  have b:|s/sqrt n|≤gaussianSaddleCap e*sqrt (logSize n p)/sqrt n:=by
    rw [abs_div,abs_of_nonneg (sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (gaussian_central_absolute P A data fac ep eu cent) (sqrt_nonneg _)
  have c₁:=c₀ (by
    intro _ j
    have hi:0≤tiltedScale n p c:=by unfold tiltedScale;positivity
    letI:=tilted_probability P k (s/sqrt n) _ j hi
    have x₁:=((hf.2 j _ b).shift (mul_nonneg tn rp.le)).mul up.le
    have x₂:=(hg.2 j _ b).mul up.le
    exact ⟨x₁.int,x₂.int,(add_le_add x₁.est x₂.est).trans_eq eq⟩)
  refine le_trans (measureReal_mono ?_) (c₁.trans ?_)
  · intro x hx
    change rootDim p* |score x-s|≤J*size T f g x at hx
    change |score x-s|≤f' _+g' _
    apply le_of_mul_le_mul_left _ zp
    apply hx.trans_eq;dsimp only [size,f',g',r,n,u];field_simp;ring
  · have h: (1+sqrt (2*log p))*d≤3*J*(2*D+T)*r:=by
      apply (mul_le_mul_of_nonneg_right (root_comparison p) nn).trans_eq
      dsimp only [d,u];field_simp;ring
    apply (mul_le_mul_of_nonneg_left (add_le_add_right h r) cp'.le).trans_eq
    dsimp only [r,n]; ring

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 18. One-sided crossing at the actual absolute-maximum cutoff -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve fitted wildCDF)
open SelfNormalized.EmpiricalCube (factorRadius)

def near {n p:ℕ} [NeZero p] (ν:ProbabilityMeasure ℝ) (a s:ℝ):Set (Rows n p):=
  {x| |score x-s|≤|fitted ν a x-s|}

theorem max_crossing {M κ K B η c:ℝ} (mn:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<B)
    (ep:0<η) (eu:η<1/2) (cp:0<c) (cu:c≤1/2) :
    ∃ δ C:ℝ,0<δ ∧ 0<C ∧
    ∀{k l p:ℕ} [NeZero k] [NeZero l] [NeZero (k+l)] [NeZero p],
    k+l≤3*k → k+l≤3*l → ∀(P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→weightClass ν B→
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)→
    rate (k+l) p<δ →
    ∀a∈Icc η (1-η), ∀s, curve A s=a →
    (sample P (k+l)).real (near ν a s)≤C*rate (k+l) p := by
  let e:=η/4
  let J₀:=2+4/η
  have jp:0<J₀:=by dsimp only [J₀];positivity
  have p₀:0<e:=by dsimp only [e];positivity
  have u₀:e<1:=by dsimp only [e];linarith
  have e₁:0<η/2:=by positivity
  obtain ⟨δ,C,D,T,dp,c₁,dn,tp,bnd⟩:=band mn kp Kp bp p₀ u₀ cp cu
  obtain ⟨V,vp,inv⟩:=inverse Kp e₁ (by linarith)
  obtain ⟨R,rp,strip⟩:=strip_cost mn Kp p₀ u₀ cp
  let J:=V*J₀
  have jpos:0<J:=mul_pos vp jp
  refine ⟨δ,C+J₀*(2*D+T)/(η/2)+R*(3*J*(2*D+T)+1),dp,by positivity,?_⟩
  intro k l p _ _ _ _ b₁ b₂ P ν A data wt fac small a ha s sa
  let n:=k+l;let r:=rate n p;let μ:=sample P n
  obtain ⟨E,f,g,pe,hf,hg,cdf⟩:=bnd b₁ b₂ P ν A data wt fac small
  let d:=size T f g
  have charge:=size_charge hf hg tp.le
  have bad:= (charge.mul jp.le).large e₁
  let Z:Set (Rows n p):={x|η/2≤J₀*d x}
  have sc:curve A s∈Icc η (1-η):=by rwa [sa]
  have sc':curve A s∈Icc (η/2) (1-η/2):=⟨by linarith only [sc.1,ep],by linarith only [sc.2,ep]⟩
  have gs:gaussianMaxCDF A s∈Icc e (1-e):=by
    simpa only [e,div_div,show (2:ℝ)*2=4 by norm_num] using Move.central_abs A e₁ sc'
  let H:Set (Rows n p):={x|rootDim p* |score x-s|≤J*d x}
  have ph:μ.real H≤R*(3*J*(2*D+T)+1)*r:=strip b₁ b₂ P A data fac gs dn tp.le jpos f g hf hg
  have sub:near ν a s ⊆ E∪Z∪H:=by
    intro x hx
    by_cases ex:x∈E
    · exact Or.inl (Or.inl ex)
    by_cases big:x∈Z
    · exact Or.inl (Or.inr big)
    right
    have sm:J₀*d x<η/2:=not_le.mp big
    have pos:0<d x:=add_pos_of_nonneg_of_pos (add_nonneg (hf.1.nn _) (hg.1.nn _)) (mul_pos tp (positive_rate n p))
    have bd (t) (ct:curve A t∈Icc (η/2) (1-η/2)):|wildCDF ν t x-curve A t|≤d x:=by
      rw [actual_eq]
      apply cdf x ex t
      rwa [show 2*e=η/2 by dsimp only [e];ring]
    let q:=fitted ν a x
    have iv:|curve A q-a|≤J₀*d x:=SelfNormalized.WildCube.Rotation.invert (P:=P) (F:=A)
      (gaussian_class_from_data P data).1 fac ep pos bd a ha
    have qc:curve A q∈Icc (η/2) (1-η/2):=by
      obtain ⟨u,v⟩:=abs_le.mp iv
      have inner_est {z w:ℝ} (hz:|z-a|≤w) (hw:w<η/2) : z∈Icc (η/2) (1-η/2):=by
        have a1:η≤a:=ha.1;have a2:a≤1-η:=ha.2
        constructor <;> linarith only [(abs_le.mp hz).1,(abs_le.mp hz).2,a1,a2,hw]
      exact inner_est iv sm
    have qq:rootDim p* |q-s|≤V*(J₀*d x):=by
      rcases le_total s q with h|h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        apply (inv p P A data fac h sc' qc).trans
        rw [sa];exact mul_le_mul_of_nonneg_left (abs_le.mp iv).2 vp.le
      · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
        apply (inv p P A data fac h qc sc').trans
        rw [sa];exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp iv).1]) vp.le
    exact ((mul_le_mul_of_nonneg_left (show |score x-s|≤|q-s| from hx) (root_pos p).le).trans qq).trans_eq
      (mul_assoc V J₀ (d x)).symm
  have pz:μ.real Z≤J₀*((2*D+T)*r)/(η/2):=bad
  have p₁:μ.real (E∪Z)≤C*r+J₀*((2*D+T)*r)/(η/2):=(measureReal_union_le ..).trans (add_le_add pe pz)
  exact ((measureReal_mono sub).trans ((measureReal_union_le ..).trans (add_le_add p₁ ph))).trans_eq (by dsimp [r,n];ring)

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 19. Both directions of disagreement for the original observations -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (curve fitted crossing)
open SelfNormalized.Experiments (maximum)
variable {p n:ℕ}

theorem unchanged (ν:ProbabilityMeasure ℝ) (x:Rows n p) (t:ℝ) :
    actual ν (rows (negs p) x) t = actual ν x t := by
  simp only [actual,flipped,abs_neg]
theorem fitted_unchanged [NeZero p] (ν:ProbabilityMeasure ℝ) (x:Rows n p) (a:ℝ) :
    fitted ν a (rows (negs p) x)=fitted ν a x := by
  change sInf {t|a≤SelfNormalized.WildCube.wildCDF ν t (rows (negs p) x)}=
    sInf {t|a≤SelfNormalized.WildCube.wildCDF ν t x}
  simp only [actual_eq,unchanged]

theorem either_max [NeZero p] (x:Rows n p) :
    maximum .absolute x=score x ∨ maximum .absolute x=score (rows (negs p) x):=by
  have eq:maximum .absolute x=max (score x) (score (rows (negs p) x)):=by
    apply le_antisymm
    · rw [SelfNormalized.Experiments.maximum_le_iff]
      intro j
      have a:column x j≤score x:=Finset.le_sup' (column x) (Finset.mem_univ j)
      have b:column (rows (negs p) x) j≤score (rows (negs p) x):=Finset.le_sup' _ (Finset.mem_univ j)
      have z:column (rows (negs p) x) j= -column x j:=by
        simp [column,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
      change |column x j|≤_
      exact abs_le.mpr ⟨neg_le.mp (z.symm.trans_le (b.trans (le_max_right ..))),a.trans (le_max_left ..)⟩
    · have w(j:Fin p):|column x j|≤maximum .absolute x:=
        (SelfNormalized.Experiments.maximum_le_iff .absolute x _).mp le_rfl j
      apply max_le <;> apply Finset.sup'_le <;> intro j _
      · exact (abs_le.mp (w j)).2
      · have z:column (rows (negs p) x) j= -column x j:=by
          simp [column,rows,negs,reflect,pm,Finset.sum_neg_distrib,neg_div]
        exact z.trans_le (neg_le.mpr (abs_le.mp (w j)).1)
  rw [eq];exact max_choice ..

def disagree [NeZero p] (ν:ProbabilityMeasure ℝ) (a s:ℝ) : Set (Rows n p) :=
  {x|¬ (maximum .absolute x≤fitted ν a x ↔ maximum .absolute x≤s)}

theorem cover [NeZero p] (ν:ProbabilityMeasure ℝ) (a s:ℝ) :
    disagree (n:=n) ν a s ⊆ near ν a s ∪ rows (negs p) ⁻¹' near ν a s := by
  intro x bad
  have h: |maximum .absolute x-s|≤|fitted ν a x-s|:=by
    change ¬ (_ ↔ _) at bad
    by_cases u:maximum .absolute x≤s
    · have f:fitted ν a x<maximum .absolute x:=not_le.mp (fun z=>bad (iff_of_true z u))
      rw [abs_of_nonpos (sub_nonpos.mpr u),abs_of_nonpos (sub_nonpos.mpr (f.le.trans u))]
      linarith
    · have f:maximum .absolute x≤fitted ν a x:=by by_contra z;exact bad (iff_of_false z u)
      have v:=(not_le.mp u).le
      rw [abs_of_nonneg (sub_nonneg.mpr v),abs_of_nonneg (sub_nonneg.mpr (v.trans f))]
      exact sub_le_sub_right f _
  rcases either_max x with h₁|h₂
  · left;rw [h₁] at h;exact h
  · right;change |score (rows (negs p) x)-s|≤|fitted ν a (rows (negs p) x)-s|
    rwa [fitted_unchanged,←h₂]

theorem crossing_dom [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p)) (a s:ℝ) :
    |crossing ν n P a s|≤(sample P n).real (disagree ν a s) := by
  let μ:=sample P n
  let X:=fun x:Rows n p=>maximum .absolute x
  let A:Set (Rows n p):={x| s<X x ∧ X x≤fitted ν a x}
  let B:Set (Rows n p):={x| fitted ν a x<X x ∧ X x≤s}
  have h:A⊆disagree ν a s:=fun x hx eq=>not_le.mpr hx.1 (eq.mp hx.2)
  have g:B⊆disagree ν a s:=fun x hx eq=>not_le.mpr hx.1 (eq.mpr hx.2)
  change |μ.real A-μ.real B|≤_
  exact abs_le.mpr ⟨by linarith only [measureReal_mono (μ:=μ) g,measureReal_nonneg (μ:=μ) (s:=A)],
    (sub_le_self _ measureReal_nonneg).trans (measureReal_mono h)⟩

theorem decision {M κ K B η:ℝ} (mn:0≤M) (kp:0<κ) (Kp:0<K) (bp:0<B)
    (ep:0<η) (eu:η<1/2) :
    ∃ C:ℝ,0<C ∧
    ∀(n p:ℕ) [NeZero n] [NeZero p],
    ∀(P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
    (A:Matrix (Fin p) (Fin p) ℝ),dataClass P M κ K→weightClass ν B→
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)→
    ∀a∈Icc η (1-η), ∀s,curve A s=a →
    (sample P n).real (disagree ν a s)≤C*rate n p := by
  obtain ⟨δ,C,dp,cp,bnd⟩:=max_crossing mn kp Kp bp ep eu (by norm_num:0<(1:ℝ)/4) (by norm_num)
  let d:=min δ 1
  have pd:0<d:=lt_min dp zero_lt_one
  refine ⟨2*C+1/d,by positivity,?_⟩
  intro n p _ _ P ν A data wt fac a ha s sa
  by_cases large:d≤rate n p
  · apply (measureReal_le_one (μ:=sample P n)).trans
    have h:=mul_le_mul_of_nonneg_left large (by positivity:0≤2*C+1/d)
    apply le_trans _ h
    rw [add_mul,one_div,inv_mul_cancel₀ pd.ne']
    exact le_add_of_nonneg_left (by positivity)
  have sm:=not_le.mp large
  have low:2≤n:=by
    have q:=sm.trans_le (min_le_right δ 1)
    by_contra! nn
    have eq:n=1:=by have z:=NeZero.pos n;omega
    rw [eq,rate_sqrt_form] at q
    have b:=logSize_ge_one 1 p
    have t:1≤sqrt (logSize 1 p):=by simpa only [sqrt_one] using sqrt_le_sqrt b
    norm_num only [Nat.cast_one,sqrt_one,div_one] at q
    exact not_le.mpr q (one_le_mul_of_one_le_of_one_le b t)
  have aux (k l:ℕ) [NeZero k] [NeZero l] [NeZero (k+l)] (bk:k+l≤3*k) (bl:k+l≤3*l)
      (small:rate (k+l) p<δ):
      (sample P (k+l)).real (disagree ν a s)≤(2*C+1/d)*rate (k+l) p:=by
    have v:=bnd bk bl P ν A data wt fac small a ha s sa
    have u:=bnd bk bl (law (negs p) P) ν (factor (negs p) A) (rotated _ P data) wt (factor_ok _ fac)
      small a ha s ((curve_eq _ A s).trans sa)
    have pull: (sample P (k+l)).real (rows (negs p) ⁻¹' near ν a s)≤
        (sample (law (negs p) P) (k+l)).real (near ν a s) :=
      ENNReal.toReal_mono (measure_ne_top _ _) ((sample_law (negs p) P (k+l)).measure_preimage_le _)
    apply ((measureReal_mono (cover ν a s)).trans (measureReal_union_le ..)).trans
    apply (add_le_add v (pull.trans u)).trans
    have r:=positive_rate (k+l) p
    rw [←add_mul,←two_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) r.le
  let k:=n/2
  let l:=n-k
  have z:k+l=n:=by dsimp [k,l];omega
  haveI:NeZero k:=⟨by dsimp [k];omega⟩
  haveI:NeZero l:=⟨by dsimp [k,l];omega⟩
  haveI:NeZero (k+l):=⟨by omega⟩
  rw [←z]
  exact aux k l (by dsimp [k,l];omega) (by dsimp [k,l];omega) (by rw [z];exact sm.trans_le (min_le_left δ 1))

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 20. Absorbing the population remainder -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (relaxed)
open SelfNormalized.Specification (ell)
def absorb : ℝ := 2+30^15*exp (1/2)
theorem absorb_pos : 0<absorb:=by unfold absorb;positivity

theorem logs_le (n:ℕ) [NeZero n] :
    (1+log n)^15≤(30:ℝ)^15*exp (1/2)*sqrt n := by
  let H:=1+log n
  have h:=Real.log_natCast_nonneg n
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have hh:H≤30*exp (H/30):=by linarith only [Real.add_one_le_exp (H/30)]
  have e: exp (log n/2) =sqrt n:=by
    rw [Real.exp_half,Real.exp_log np]
  apply (pow_le_pow_left₀ (by positivity) hh 15).trans_eq
  rw [mul_pow,←Real.exp_nat_mul,show (↑(15:ℕ):ℝ)*(H/30)=1/2+log n/2 by dsimp only [H];norm_num;ring,exp_add,e,mul_assoc]

theorem rate_sq (n p:ℕ) [NeZero n] [NeZero p] :
    rate n p ^ 2=logSize n p ^3/(n:ℝ) := by
  rw [rate_sqrt_form,div_pow,mul_pow,sq_sqrt (by exact zero_le_one.trans (logSize_ge_one n p)),
    sq_sqrt (Nat.cast_nonneg _)]
  ring
theorem relaxed_absorbed {n p:ℕ} [NeZero n] [NeZero p] (sm:rate n p≤1):
    relaxed n p ≤ absorb*rate n p := by
  let L:=ell p;let H:=1+log n;let D:=logSize n p
  have hn:=log_natCast_nonneg n;have hp:=log_natCast_nonneg p
  have ln:0≤L:=by dsimp [L,ell];positivity
  have hh:0≤H:=by dsimp [H];positivity
  have le:L≤D:=by dsimp [L,ell,D,logSize];linarith
  have ls:L^3≤D^3:=pow_le_pow_left₀ ln le _
  have q:L^2*H^5≤D^3+H^15:=by
    rcases le_total (H^5) L with h|h
    · exact (mul_le_mul_of_nonneg_left h (sq_nonneg L)).trans
        ((by ring : L^2*L=L^3).le.trans (ls.trans (le_add_of_nonneg_right (by positivity))))
    · have g:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ln h 2) (pow_nonneg hh 5)
      exact g.trans ((by ring : (H^5)^2*H^5=H^15).le.trans (le_add_of_nonneg_left (pow_nonneg (ln.trans le) 3)))
  let Z:=(30:ℝ)^15*exp (1/2)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos n)
  have sn:=sqrt_pos.mpr np
  have rn:0≤rate n p:=(positive_rate n p).le
  have a:H^15/n≤Z*rate n p:=by
    apply (div_le_div_of_nonneg_right (logs_le n) np.le).trans
    have u:Z*sqrt n/n=Z*(1/sqrt n):=by
      change ((30:ℝ)^15*exp (1/2))*sqrt n/n=_; dsimp only [Z];field_simp;rw [mul_assoc _ (sqrt (n:ℝ)),Real.mul_self_sqrt np.le]
    have d1:=logSize_ge_one n p
    have d2:1≤sqrt (logSize n p):=by simpa only [sqrt_one] using sqrt_le_sqrt d1
    rw [u,rate_sqrt_form]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (one_le_mul_of_one_le_of_one_le d1 d2) sn.le) (by dsimp [Z];positivity)
  have y:D^3/n≤rate n p:=by
    rw [show D^3/(n:ℝ)=rate n p^2 from (rate_sq n p).symm]
    nlinarith only [rn,sm]
  have b:L^3+L^2*H^5≤D^3+(D^3+H^15):=add_le_add ls q
  change (L^3+L^2*H^5)/(n:ℝ)≤(2+Z)*rate n p
  apply (div_le_div_of_nonneg_right b np.le).trans
  rw [add_div,add_div]
  linarith only [y,a]

end OrdinaryWildThreeHalves.TwoSided
end
end

/-! ## 21. Uniform coverage, the Gaussian limit and growing dimension -/

section
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.TwoSided
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

open SelfNormalized.WildCube (Parameters Data Upper GaussianLimit curve fitted signedError
  deterministic_cube uniform_iff reference_level error_identity relaxed)
open SelfNormalized.EmpiricalCube (factorRadius cube)
open SelfNormalized.Experiments (wildSingle uniformError)
variable {ν:ProbabilityMeasure ℝ} {B η β M κ K b ρ:ℝ}

/-- All positive sample sizes and dimensions, without an upper bound on p.
The theorem uses only the first two multiplier moments and bounded support. -/
theorem coverage (mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1/2)
    (bp:0<b) (r0:0≤ρ) (r1:ρ<1) (w:weightClass ν B) :
    ∃ C S:ℝ,0<C ∧ 0<S ∧ ∀(n p:ℕ) [NeZero n] [NeZero p],
    ∀ P:ProbabilityMeasure (Vec p),Data S M κ K b ρ n P →
      uniformError P (wildSingle (n:=n) ν .absolute) η ≤ C*rate n p := by
  have wp:0<1+|B|:=by positivity
  have wt:weightClass ν (1+|B|):=by
    refine ⟨w.1,w.2.1,?_⟩
    filter_upwards [w.2.2] with x hx
    exact hx.trans (by linarith only [le_abs_self B])
  obtain ⟨L,lp,changeBound⟩:=decision mn kp Kp wp ep eu
  obtain ⟨C,S,cp,sp,pop⟩:=deterministic_cube mn kp Kp bp r0 r1
  have z:=absorb_pos
  refine ⟨1+C*absorb+L,S,by positivity,sp,?_⟩
  intro n p _ _ P data
  have law:=Move.design data
  obtain ⟨A,fac⟩:=correlation_factor_exists P kp.le law
  apply (uniform_iff ep eu P).mpr
  intro a ha
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith only [ha.2,ep]
  have rp:=positive_rate n p
  by_cases sm:rate n p≤1
  · let s:=factorRadius A a
    have sa:curve A s=a:=reference_level P A data.std fac ep ha
    have cross:=(crossing_dom ν P a s).trans (changeBound n p P ν A law wt fac a ha s sa)
    have fixed:=pop n p P A data fac s
    change |SelfNormalized.Specification.rectangleMass P n (cube s)-curve A s|≤_ at fixed
    rw [sa] at fixed
    rw [error_identity ν n P ap au s]
    apply (abs_add_le ..).trans
    apply (add_le_add (fixed.trans (mul_le_mul_of_nonneg_left (relaxed_absorbed sm) cp.le)) cross).trans
    linarith only [rp]
  · let E:= {x:Rows n p | wildSingle ν .absolute x a}
    change |(sample P n).real E-a|≤_
    have unit:|(sample P n).real E-a|≤1:=by
      have lo:0≤(sample P n).real E:=measureReal_nonneg
      have hi:(sample P n).real E≤1:=measureReal_le_one
      exact abs_le.mpr ⟨by linarith,by linarith⟩
    apply unit.trans
    exact one_le_mul_of_one_le_of_one_le (by linarith only [lp,mul_pos cp z]) (not_le.mp sm).le

/-- General single wild bootstrap for the absolute maximum at first order.
The limit for independent Gaussian entries remains on its finer scale. -/
theorem single (h:Parameters ν B η β M κ K b ρ):
    Upper rate ν η β M κ K b ρ ∧ GaussianLimit ν η β := by
  obtain ⟨C,S,cp,sp,bnd⟩:=coverage h.moment h.lower (h.lower.trans_le h.ordered)
    h.eta_pos h.eta_lt h.freq_pos h.gap_lo h.gap_hi (Move.transfer_weight h.weights)
  refine ⟨⟨C,S,cp,sp,?_⟩,SelfNormalized.WildCube.Cone.theorem_4_3_single_gaussian h⟩
  intro n p _ _ _ P d
  exact bnd n p P d

/-- The sample size and dimension may vary along any sequence. The row law
can change with both. The same projected gap parameters work throughout. -/
theorem consistent (mn:0≤M) (kp:0<κ) (Kp:0<K) (ep:0<η) (eu:η<1/2)
    (bp:0<b) (r0:0≤ρ) (r1:ρ<1) (w:weightClass ν B) :
    ∃S:ℝ,0<S ∧ ∀ (N P:ℕ→ℕ) [∀i,NeZero (N i)] [∀i,NeZero (P i)],
    Tendsto N atTop atTop →
    Tendsto (fun i=>log (P i)/(N i:ℝ)^(1/3:ℝ)) atTop (𝓝 0) →
    ∀ Q:(i:ℕ)→ProbabilityMeasure (Vec (P i)), (∀ i,Data S M κ K b ρ (N i) (Q i)) →
    Tendsto (fun i=>uniformError (Q i) (wildSingle (n:=N i) ν .absolute) η) atTop (𝓝 0):=by
  obtain ⟨C,S,_,sp,est⟩:=coverage mn kp Kp ep eu bp r0 r1 w
  refine ⟨S,sp,?_⟩
  intro N P _ _ ng dim Q hq
  have lim:= (logarithmic_dimension_rate N P ng dim).const_mul C
  rw [mul_zero] at lim
  apply squeeze_zero _ (fun i=>est (N i) (P i) (Q i) (hq i)) lim
  intro i
  have bnd:= (uniform_iff (n:=N i) (ν:=ν) ep eu (Q i)).mp
    (le_refl (uniformError (Q i) (wildSingle (n:=N i) ν .absolute) η))
  exact le_trans (abs_nonneg _) (bnd η ⟨le_rfl, by linarith⟩)

end OrdinaryWildThreeHalves.TwoSided
end
end
