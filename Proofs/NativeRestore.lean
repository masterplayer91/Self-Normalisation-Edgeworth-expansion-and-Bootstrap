import RetainedClipping
open MeasureTheory Real Filter Set
open scoped BigOperators ENNReal symmDiff
noncomputable section
namespace SelfNormalized.AdaptiveRestore
open FaceDeletion Deletion EndpointVariance
private theorem central_one {x:ℝ}(xn:0≤x)(xu:x≤2):1≤centralFactor*gaussianTail x:=by
  have z:=gaussian_mass_budget (t:=x) (k:=2) (by nlinarith)
  norm_num only [show (2:ℝ)*2=4 by norm_num] at z
  have d:0<(sqrt (2*π))⁻¹*exp (-1):=by positivity
  unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ d];linarith

/-- The barrier m−z²/2≥n−x²/2 implies the original fixed cutoff is admissible
in the child sample, i.e., z≤sqrt(m)/τ. This includes all actually visited
small sample sizes: z≥2 at a nonterminal step also forces m≥2. -/
theorem retained_scale {n m:ℕ} {τ h x z:ℝ}(t1:1≤τ)(xn:0≤x)(xh:x≤h)(zn:0≤z)(zx:z≤x)
    (scale:τ^2*h^2=n)(bar:(n:ℝ)-x^2/2+z^2/2≤m):
    z≤sqrt m/τ:=by
  have tp:0<τ:=by linarith
  have T:0≤τ^2-1/2:=by nlinarith [sq_nonneg (τ-1)]
  have z2:=pow_le_pow_left₀ zn zx 2
  have x2:=pow_le_pow_left₀ xn xh 2
  have m2: (z*τ)^2≤m:=by nlinarith only [bar,scale,mul_le_mul_of_nonneg_left z2 T,mul_le_mul_of_nonneg_left x2 (sq_nonneg τ)]
  exact (le_div_iff₀ tp).mpr (le_sqrt_of_sq_le m2)

/-- Positive lower and upper faces, with either convention at equality, share
the same weighted price for hard coordinate truncation. Only the truncated
law has to be estimated in the smaller sample sizes. -/
theorem native_restore (μ:Measure ℝ) [IsProbabilityMeasure μ] {m:ℕ} {τ h x K:ℝ}(t1:1≤τ)(xn:0≤x)(xh:x≤h)
    (scale:τ^2*h^2=(m+1:ℕ))(Kp:0≤K)
    (small:((m+1:ℕ):ℝ)*μ.real (marks τ)*(2*exp 1)≤1/2)
    (upperBound:∀k≤m+1,∀z:ℝ,2≤z→z≤sqrt k/τ→
         upper μ k (truncate τ) z≤K*gaussianTail z)
    (D:Set ℝ)(stable:∀y<x,∀z<x,y∈D ↔ z∈D):
    (iid μ (m+1)).real (decision D id ∆ decision D (truncate τ)) ≤
       (max centralFactor (4*exp 1*(max centralFactor (2*K))))*(((m+1:ℕ):ℝ)*μ.real (marks τ))*gaussianTail x :=by
  let B:=max centralFactor (2*K)
  have B0:0≤B:=(by positivity : 0≤2*K).trans (le_max_right ..)
  have CB:centralFactor≤B:=le_max_left ..
  have KB:2*K≤B:=le_max_right ..
  let N:ℝ:=(m+1:ℕ)
  let F:=N-x^2/2
  have F0:0≤F:=by
    have h2:=pow_le_pow_left₀ xn xh 2
    have τ2:1≤τ^2:=one_le_pow₀ t1
    have b:=le_mul_of_one_le_left (sq_nonneg h) τ2
    dsimp only [F,N];nlinarith only [b,scale,h2,sq_nonneg x]
  have far:F+x^2/2≤(m+1:ℕ):=by dsimp [F,N];linarith
  have cut(k:ℕ)(kn:k≤m+1)(z:ℝ)(z2:2≤z)(zx:z≤x)(bar:F+z^2/2≤k):upper μ k (truncate τ) z≤K*gaussianTail z:=
    upperBound k kn z z2 (retained_scale t1 xn xh (by linarith) zx scale bar)
  let z:=sqrt (x^2-2)
  let L:=max centralFactor (4*exp 1*B)
  have tailp:0≤gaussianTail x:=ENNReal.toReal_nonneg
  let mark:=((m+1:ℕ):ℝ)*μ.real (marks τ)
  have mp:0≤mark:=by dsimp [mark];positivity
  by_cases x2:2≤x
  · have zz:0≤z:=sqrt_nonneg _
    have ze:z^2=x^2-2:=sq_sqrt (by nlinarith)
    have zx:z≤x:=(sqrt_le_iff).mpr ⟨xn,by linarith⟩
    have keep:F+z^2/2≤m:=by rw [ze];push_cast at far;linarith only [far]
    have rest:=restore_uniform μ τ (m+1) F0 B0 CB KB small cut m (by omega) z zz zx keep
    apply (scalar_face_relative μ τ x D x2 stable B B0 ?_).trans
    · change _≤L*mark*gaussianTail x
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right ..) mp) tailp
    intro f ff
    apply (measureReal_mono (show {y:Fin m→ℝ|z<root (fun i=>f (y i))}⊆{y|z≤root (fun i=>f (y i))} from fun y hy=>(show z<root (fun i=>f (y i)) from hy).le)).trans
    change upper μ m f z≤B*gaussianTail z
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ff
    rcases ff with hfi|hfi
    · rw [hfi];exact rest
    · rw [hfi];by_cases mid:2≤z
      · exact (cut m (by omega) z mid zx keep).trans (mul_le_mul_of_nonneg_right (by linarith only [KB,Kp]) ENNReal.toReal_nonneg)
      · exact (measureReal_le_one (μ:=iid μ m)).trans ((central_one zz (le_of_not_ge mid)).trans (mul_le_mul_of_nonneg_right CB ENNReal.toReal_nonneg))
  · apply (central μ τ D).trans
    have g:=mul_le_mul_of_nonneg_left (central_one xn (le_of_not_ge x2)) mp
    have inc:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left centralFactor (4*exp 1*B)) mp) tailp
    change mark≤L*mark*gaussianTail x
    dsimp only [L];nlinarith only [g,inc]

end SelfNormalized.AdaptiveRestore
