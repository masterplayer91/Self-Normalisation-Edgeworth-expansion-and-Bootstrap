import ModeEstimates

noncomputable section
namespace SelfNormalized.RetainedJoin
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments PopulationAssembly RowCoefficient GrowingGaussian CutProjection ProjectionSummation RectangleSieve PhysicalAssembly CoarseSample
open scoped BigOperators Topology

/-- All dimensions, all hyper-rectangles. Once the retained sample-deletion and low-dimensional relative
comparison are established, the high-dimensional rate follows without any remaining Gaussian, coefficient,
localization, or combinatorial assumption, including the extended zero-skewness range. -/
theorem from_retained {z:Bool} {s:ℕ} (sz:z=true→s=2) (ss:2≤s) {q M κ K bC ρ:ℝ}
    (lo:(s+1:ℕ)≤q) (hi:q≤(s+2:ℕ)) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (samples:Sampling z s q M κ K bC ρ):Rate z s q M κ K bC ρ := by
  have q3:3≤q:=(show (3:ℝ)≤(s+1:ℕ) by exact_mod_cast (show 3≤s+1 by omega)).trans lo
  have q0:0≤q:=by linarith
  obtain ⟨c,cp,precisionChoice⟩:=samples
  let precision:=momentExponent K c+2
  have piPos:0<precision:=by
    have v:=one_le_rpow (show 1≤1+c by linarith) Kp.le
    dsimp [precision,momentExponent];linarith
  obtain ⟨L,lp,forC⟩:=precisionChoice precision piPos
  let B:=1+2/sqrt (endpointDecay M)
  have hB:1≤B:=by dsimp [B];linarith [div_nonneg (by norm_num : (0:ℝ)≤2) (sqrt_nonneg (endpointDecay M))]
  have hHeight(p:ℕ)(hp:0<p)(D:ℝ)(hD:1≤D):
      0≤sampleHeight M p D ∧ 1+sampleHeight M p D≤B*D*sqrt (ell p) :=
    ⟨sqrt_nonneg _,sampleHeight_budget hp m0 hD⟩
  obtain ⟨C,cpp,rare⟩:=bounded_joint_envelope (sampleHeight M) B hB hHeight s ss lo hi m0 kp Kp
  obtain ⟨Cstar,Cdel,Csp,Cdp,eval⟩:=forC C cpp
  obtain ⟨Ccoef,Cep,poly⟩:=poly_mode sz ss lo hi m0 lp kp Kp
  obtain ⟨Dthreshold,ready⟩:=eventually_atTop.1 (((eval.and rare).and poly).and (physical_degree lp cpp))
  let D₀:=max (max 3 (exp 1)) Dthreshold
  have D₃:3≤D₀:=(le_max_left _ _).trans (le_max_left _ _)
  have Dexp:exp 1≤D₀:=(le_max_right _ _).trans (le_max_left _ _)
  let γ:=exp (1-D₀)
  let Z:=modeZ z s κ M
  let H:=coarseH s κ M
  have Zp:0≤Z:=by cases z <;> simp [Z,modeZ,rareConstant_nonneg s κ m0]
  have Hp:0≤H:=coarseH_nonneg s κ m0
  let C₁:=2*Cdel+2+Ccoef+4+4*Z+2*Z
  let C₂:=(1+γ⁻¹)*(1+((s-1:ℕ):ℝ)*H)
  let Ctot:=1+|C₁|+|C₂|
  refine ⟨Ctot,Cstar,by dsimp [Ctot];positivity,Csp,?_⟩
  intro n p hn hp P A std mom sp fac gap mode
  let b:=tailScale n p q
  let a:=scaleA z s n p
  let D:=logCut (b+a)
  have ellp:0<ell p:=by unfold ell;linarith [log_nonneg (by exact_mod_cast hp : (1:ℝ)≤p)]
  have bp:0<b:=by dsimp [b,tailScale];positivity
  have wp:0≤wScale n p:=by dsimp [wScale];positivity
  have ap:0≤a:=a_nonneg wp
  have rp:0<b+a:=by linarith
  have d1:1≤D:=by dsimp [D,logCut];linarith [le_max_left 0 (log (b+a)⁻¹)]
  have rr:0≤targetRate a b q D:=add_nonneg ap (mul_nonneg bp.le (rpow_nonneg (zero_le_one.trans d1) _))
  dsimp only
  intro T rt
  change |rectangleMass P n T-expansion P A T s n|≤Ctot*targetRate a b q D
  by_cases small:b+a≤γ
  · obtain ⟨above,eps⟩:=scale_small rp (γ:=γ) rfl (by linarith :2≤D₀) small
    change D₀≤D at above
    change b+a=exp (1-D) at eps
    obtain ⟨⟨⟨sam,ra⟩,pol⟩,deg⟩:=ready D ((le_max_right _ _).trans above)
    have d3:3≤D:=D₃.trans above
    have bsm:b≤exp (1-D):=eps ▸ le_add_of_nonneg_right ap
    have asm:a≤exp (1-D):=eps ▸ le_add_of_nonneg_left bp.le
    have loc:=loc_mode sz ss hn hp P A q3 lo m0 kp Kp d3 std mom sp fac mode asm
    have est:=sam hn hp eps P A std mom sp fac gap mode
    have r:= mode_regime sz P mode asm
    obtain ⟨dp1,dup,db,dc⟩:=deg
    have localize:=join P A hp std sp fac kp Kp d1 (Ddef:=rfl) eps bp.le ap q0 cpp Cep.le Zp
      dp1 dup db dc loc est
      (fun I ord iw J=>ra P A I hn hp dp1 std mom sp fac bsm r ord iw J)
      (fun T rect=>pol hn hp bsm asm P A T std mom sp fac mode rect)
    have sm:b+a≤1:=by rw [eps];exact exp_le_one_iff.mpr (by linarith)
    have lg:1≤log D:=by simpa using log_le_log (exp_pos 1) (Dexp.trans above)
    have bnd:=all_population_rectangles (n:=n) P A s b a q K c Cdel Ccoef 4 (4*Z) (2*Z) bp.le ap q0 rp sm lg
      Kp cp Cdp Cep.le (by positivity) localize T rt
    exact bnd.trans (mul_le_mul_of_nonneg_right (show C₁≤Ctot by dsimp [Ctot];linarith [le_abs_self C₁,abs_nonneg C₂]) rr)
  · have coef:=fun j hj=>coarse_coeff_mode sz P A q3 lo m0 kp Kp hn hp std mom sp fac mode rt (j:=j) hj
    have bnd:=coarse_population (n:=n) P A T s b a q γ H bp.le ap q0 (exp_pos _) (le_of_not_ge small) Hp coef
    exact bnd.trans (mul_le_mul_of_nonneg_right (show C₂≤Ctot by dsimp [Ctot];linarith [le_abs_self C₂,abs_nonneg C₁]) rr)

/-- The two retained physical probability estimates imply precisely the manuscript specification in arbitrary skewness. -/
theorem high_order {s:ℕ} (ss:2≤s) {δ M κ K bC ρ:ℝ} (d0:0≤δ) (d1:δ≤1) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (sampling:Sampling false s (s+1+δ) M κ K bC ρ) : HighOrderRemainder s δ M κ K bC ρ := by
  have lo:(s+1:ℕ)≤(s:ℝ)+1+δ:=by push_cast;linarith
  have hi:(s:ℝ)+1+δ≤(s+2:ℕ):=by push_cast;linarith
  obtain ⟨C,Cstar,cp,sp,h⟩:=from_retained (by simp) ss lo hi m0 kp Kp sampling
  refine ⟨C,Cstar,cp,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap T rt
  exact h n p hn hp P A std mom spec fac gap (by intro e;cases e) T rt

/-- Long zero joint skewness range: the log cutoff contains b alone, and the leading approximation
is exactly Gaussian. No smallness of (wScale n p)^2 occurs anywhere in this statement. -/
theorem two_term_zero {q M κ K bC ρ:ℝ} (q3:3≤q) (q4:q≤4) (m0:0≤M) (kp:0<κ) (Kp:0<K)
    (sampling:Sampling true 2 q M κ K bC ρ):
    ∃C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p) (A:mat p),standardRows P→momentBound P q M→
    spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→projectedGap P ⌈Cstar*(1+log n)⌉₊ bC ρ→third P→
    ∀T,isRectangle T→|rectangleMass P n T-gaussianBoundary A T 0|≤C*(tailScale n p q*(logCut (tailScale n p q))^(q+1)) := by
  obtain ⟨C,Cstar,cp,sp,h⟩:=from_retained (by simp) (s:=2) (by decide) (by norm_num;exact q3)
    (by norm_num;exact q4) m0 kp Kp sampling
  refine ⟨C,Cstar,cp,sp,?_⟩
  intro n p hn hp P A std mom spec fac gap third T rt
  have e:=h n p hn hp P A std mom spec fac gap (fun _=>third) T rt
  rw [CubicWord.zeroExpansion P q3 mom std third] at e
  simpa [scaleA,targetRate] using e
end SelfNormalized.RetainedJoin
