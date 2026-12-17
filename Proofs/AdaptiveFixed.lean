import AdaptiveNativeRates
open MeasureTheory Real Set Filter
open scoped BigOperators ENNReal Topology symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Specification Experiments PhysicalTail EndpointVariance ScalarMarked CutProjection
set_option maxHeartbeats 500000
/-- Log-free native nonlinear coupling for the fixed-p branch, uniform among all
faces below the power band. In fact its constant is independent of p. -/
theorem native_curvature {q M b ρ₀ ρ:ℝ} (hq:3≤q) (q4:q≤4) (M0:0≤M) (bp:0<b)
    (rn:0≤ρ₀) (rg:ρ₀<ρ) (r1:ρ<1):
    ∃ C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀ {p:ℕ} (P:RowLaw p) (j:Fin p) (x:ℝ) (weak:Bool),
    0≤x → 1+x≤(n:ℝ)^(1/64:ℝ) → momentBound P q M → standardRows P → projectedGap P 1 b ρ₀ →
    let r:=(sqrt n)⁻¹
    let τ:=(r*(1+x))⁻¹
    let u:=fun y:Vec p=>truncate τ (y j)
    let f:=fun y=>r*u y-r^2*x/2*(u y^2-1)
    (array (P:Measure (Vec p)) n).real ({z|exceed weak x (Deletion.root (fun i=>u (z i)))} ∆ {z|exceed weak x (rowsum f z)}) ≤
      C*(n:ℝ)^(1-q/2):=by
  obtain ⟨K,B,Kp,Bp,ht⟩:=relative_tangent hq q4 M0 bp rn rg r1
  obtain ⟨T,Th⟩:=Filter.eventually_atTop.mp ht
  let G:=64*(1+SharpArbitraryMarks.gaussianAbsolute 6)
  have Gn:0≤SharpArbitraryMarks.gaussianAbsolute 6:=integral_nonneg fun y=>rpow_nonneg (abs_nonneg _) _
  have Gp:0<G:=by dsimp [G];positivity
  refine ⟨B*(1+(1+M)^2)*G,by positivity,?_⟩
  have cv:Tendsto (fun n:ℕ=>(n:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0):=(tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/4)).comp tendsto_natCast_atTop_atTop
  have grow:=((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/4)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop T
  have once (c:ℝ):∀ᶠ n:ℕ in atTop,c*(n:ℝ)^(-(1/4):ℝ)≤1:=by
    have z: Tendsto (fun n:ℕ=>c*(n:ℝ)^(-(1/4):ℝ)) atTop (𝓝 0):=by simpa only [mul_zero] using (tendsto_const_nhds (x:=c)).mul cv
    exact z.eventually_le_const (by norm_num)
  filter_upwards [grow,once K,once (4*(1+M)),eventually_ge_atTop 2] with n big s0 s1 n2
  intro p P j x weak xn hmax mom std gap r τ u f
  let h:=1+x
  have h1:1≤h:=by dsimp [h];linarith
  have hp:0<h:=by linarith
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have np:0<(n:ℝ):=by linarith
  have rp:0<r:=inv_pos.mpr (sqrt_pos.mpr np)
  let γ:=∫y:Vec p,(y j)^3 ∂(P:Measure _)
  have gn:|γ|≤1+M:=signed_skew_bound P j hq mom
  obtain ⟨tG,size,nrm,D0,D1,D2⟩:=native_rates n1 hq q4 M0 h1 hmax gn
  change (n:ℝ)^(1/4:ℝ)≤τ at tG
  have ah:max 1 x≤h:=max_le h1 (by dsimp [h];linarith)
  have sK:(n:ℝ)*(K*τ^(-q))≤1:=by
    calc _=K*((n:ℝ)*τ^(-q)):=by ring
         _ ≤ _ :=(mul_le_mul_of_nonneg_left D0 Kp.le).trans s0
  have H:=Th τ (big.trans tG) P j r x h weak n2 nrm rp xn ah size mom std gap sK (D1.trans s1)
  let β:=(n:ℝ)^(1-q/2)
  have bn:0≤β:=rpow_nonneg np.le _
  have Qn:0≤Deletion.gaussianTail x:=ENNReal.toReal_nonneg
  have part:=mul_le_mul_of_nonneg_left D2 (by positivity : 0≤B*Deletion.gaussianTail x)
  have cut:=mul_le_mul_of_nonneg_left (sixth_gaussian xn) (by positivity : 0≤B*(1+(1+M)^2)*β)
  apply H.trans (part.trans _)
  change B*Deletion.gaussianTail x*((1+(1+M)^2)*β*h^6)≤_
  calc _=(B*(1+(1+M)^2)*β)*(h^6*Deletion.gaussianTail x):=by ring
       _ ≤ _ :=cut.trans_eq (by dsimp only [G,β];ring)
end SelfNormalized.AdaptiveMarks
end
