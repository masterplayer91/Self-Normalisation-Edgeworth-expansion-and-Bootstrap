import PhysicalRankCenters
import CubicRowInputs
open MeasureTheory Finset Set Real Metric Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Experiments Specification GrowingGaussian EmpiricalGaussian EmpiricalReservoir EmpiricalCube EmpiricalFrequency ShiftedInversion Cramer
open PolynomialBandShift (Frame features)

/-- Supplies both physical inputs to protected same-sample crossing. The
scalar row uses the actual face Jacobian at the actual (cubic-capped)
population point. The source Cramér window [b,U] gives [2b,U/2],
uniformly for every central rank, coordinate and regular parent. -/
theorem physical_rank_source (p:ℕ){κ K η b ρ M B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(eu:η≤1/2)
    (rl:ρ<1)(Mp:0≤M)(second:Bool):
    ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ](X:Ω→Vec (p+1))(r:Ω→ℝ),
      ∀{q d:ℕ}(F:Frame (p+1) q d){a U:ℝ},3≤d→Measurable X→Measurable r→
      let h:=(sqrt (n:ℝ))⁻¹
      (∀x,1≤r x ∧ h*r x≤B ∧ ‖X x‖≤r x)→(∫x,r x^2 ∂μ)≤M→(∀i,∫x,X x i ∂μ=0)→
      (∀i,secondRow μ X i i=1)→spectrum (Matrix.of (secondRow μ X)) κ K→a∈Icc η (1-η)→
      (∀s∈PolynomialBandShift.band b U,‖∫x,liftedPhase (fun i y=>features F i (X y)) s x ∂μ‖≤ρ)→
      let q:=populationFace μ X a h
      q∈faceCenters (p+1) κ K η 1 (1+M) 1 ∧
      ∀j (t:ℝ),2*b≤|t|→|t|≤U/2→
        ‖phi μ (fun x=>t*(X x j-h*((fderiv ℝ (correctedFace second j) q).comp faceLoad) (centeredFaceCell μ X h x)))‖≤(1+ρ)/2:=by
  choose d₀ C dp cp work using fun j:Fin (p+1)=>corrected_taylor p (B:=1) (W:=1+M) (H:=1) kp Kp ep eu second j
  let H:=∑j,C j
  have hp:0≤H:=sum_nonneg (fun i _=>cp i)
  have cj(j):C j≤H:=single_le_sum (fun i _=>cp i) (mem_univ j)
  let J:ℝ:=(faceCount (p+1):ℝ)*H
  let ρ₀:ℝ:=(1+ρ)/2
  have gap:0<ρ₀-ρ:=by dsimp [ρ₀];linarith
  have small:∀ᶠ n:ℕ in atTop,2*J≤sqrt (n:ℝ):=by
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop ((2*J)^2)] with n nn
    exact le_sqrt_of_sq_le nn
  have grow:∀ᶠ n:ℕ in atTop,2*M/(ρ₀-ρ)≤(n:ℝ):=(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  filter_upwards [small,grow,eventually_ge_atTop 1] with n nJ nM n1
  intro Ω _ μ _ X r k d F a U d3 xm rm h rx e2 me unit sp level band q
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have sn:0<sqrt (n:ℝ):=sqrt_pos.mpr np
  have ph:0<h:=inv_pos.mpr sn
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (by exact_mod_cast n1:(1:ℝ)≤n))
  have hs:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
  have er:Integrable (fun x=>r x^2) μ:=by
    apply (integrable_const (μ:=μ) ((B/h)^2)).mono' (rm.pow_const 2).aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact pow_le_pow_left₀ (zero_le_one.trans (rx x).1) ((le_div_iff₀ ph).2 (by simpa [mul_comm] using (rx x).2.1)) 2
  have qc:=physical_rank_center μ X xm r er e2 (fun x=>(rx x).2.2) ph.le h1 me unit sp ep.le level
  refine ⟨qc,?_⟩
  intro j t low high
  let inc:Fin 1↪Fin (p+1):=⟨fun _=>j,fun u v _=>Subsingleton.elim u v⟩
  let L:Fin 1→V (faceCount (p+1))→L[ℝ]ℝ:=fun _=>(fderiv ℝ (correctedFace second j) q).comp faceLoad
  have ub(i):‖L i‖≤H:=by
    apply ((fderiv ℝ (correctedFace second j) q).opNorm_comp_le faceLoad).trans
    calc _≤C j*1:=mul_le_mul (work j q qc).1 (faceLoad_norm _) (norm_nonneg _) (cp j)
         _≤H:=by simpa using cj j
  have sm:|h| *(1:ℝ)*((faceCount (p+1):ℝ)*H)≤1/2:=by
    rw [abs_of_pos ph,mul_one];change (sqrt (n:ℝ))⁻¹*J≤1/2
    rw [←div_eq_inv_mul,div_le_iff₀ sn];linarith only [nJ]
  let tt:V 1:=fun _=>t
  have normt:‖tt‖=|t|:=by simp [tt,pi_norm_const,Real.norm_eq_abs]
  have est:=physical_cubic_gap μ F d3 X xm (meanFaceCell μ X h) inc (fun _=>1) h L hp ub (fun i=>abs_one) (by rwa [abs_of_pos ph]) (by simpa using sm) band tt (normt ▸ low) (normt ▸ high)
  have price:=capped_row_bernoulli μ X xm r rm ph rx e2
  have yq:2*M/(n:ℝ)≤ρ₀-ρ:=(div_le_iff₀ np).2 (by linarith only [(div_le_iff₀ gap).1 nM])
  rw [hs,←div_eq_inv_mul] at price
  have cost:ρ+2*μ.real {x|1<h*‖X x‖}≤ρ₀:=by rw [mul_div_assoc] at yq;linarith
  apply le_trans _ cost
  have eq:linLoad (cubicAffine X (meanFaceCell μ X h) inc (fun _=>1) h L true) tt =
      fun x=>t*(X x j-h*((fderiv ℝ (correctedFace second j) q).comp faceLoad) (centeredFaceCell μ X h x)):=by
    funext x;simp [linLoad,Fin.sum_univ_one,cubicAffine,L,inc,tt,centeredFaceCell]
  rwa [eq] at est
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.physical_rank_source
