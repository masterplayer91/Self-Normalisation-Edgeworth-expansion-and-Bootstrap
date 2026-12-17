import DeepFittedCDF
import CoupledFaces
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
open PositiveScalar

theorem residual_lipschitz {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (g:E→E)(L:ℝ≥0)(gl:LipschitzWith L g)(a:E)(e:ℝ)(ep:|e|≤1):
    LipschitzWith (1+L) (fun x:E=>x-g (a+e • x)):=by
  apply LipschitzWith.of_dist_le_mul;intro x y
  have d:=gl.dist_le_mul (a+e • x) (a+e • y)
  simp only [dist_eq_norm] at d
  rw [show a+e • x-(a+e • y)=e • (x-y) by rw [smul_sub];abel,norm_smul,Real.norm_eq_abs] at d
  rw [dist_eq_norm,dist_eq_norm,show (x-g (a+e • x))-(y-g (a+e • y))=(x-y)-(g (a+e • x)-g (a+e • y)) by abel]
  apply (norm_sub_le ..).trans
  calc ‖x-y‖+‖g (a+e • x)-g (a+e • y)‖≤‖x-y‖+(L:ℝ)*(|e| *‖x-y‖):=add_le_add_left d _
       _ ≤ ‖x-y‖+(L:ℝ)*(1*‖x-y‖):=add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ep (norm_nonneg _)) L.2) _
       _ = _:=by push_cast;ring

/-- Bracket the genuine labelled, unsmoothed held-out event using the smooth block law.
For order=8,k=7 this bound is O(n^-7), uniformly even over the frozen offsets.
The h·sum and the Gaussian noises are the actual joint vector experiments. -/
theorem deep_fitted_error (order:ℕ){p:ℕ}[NeZero p](G:ℕ)(gN:p+1<G){b ρ α τ B:ℝ}
    (bp:0<b)(rp:0≤ρ)(rr:ρ<1)(ap:0<α)(zp:0<τ)(B0:0<B)
    (g:EV p→EV p)(gd:ContDiff ℝ (2:ℕ) g)
    (L:ℝ≥0)(lip:LipschitzWith L g)(M R δ:ℝ)(M0:0≤M)(dp:0<δ)
    (bound:∀x,‖g x‖≤M)(cut:∀x,R<‖x‖→g x=0)(sm:δ*((L:ℝ)+M)≤1/2):
    ∃K:ℝ, 0≤ K ∧ ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV p))[IsProbabilityMeasure μ]{h:ℝ},
      0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^(order+1)→
      (∀ᵐ x ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
      (∀w:EV p,b≤‖w‖→‖w‖≤(n:ℝ)^(order+1)→‖charFun μ w‖≤ρ)→
      let c:=(2*Real.pi)⁻¹
      let laws:=fun i=>groupLaw μ (m i) h
      let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^order)
      let P:=(sumGroups laws).map (fun x=>c • x)
      let Λ:=(sumGroups ν).map (fun x=>c • x)
      ∀(N k:ℕ)(a:EV p)(e:ℝ), |e|≤δ→2*|e|≤1→
      ∀(q:Fin N→(EV p→L[ℝ]ℝ))(v:Fin N→EV p),(∀j,‖q j‖≤1)→(∀j,‖v j‖≤1)→(∀j,q j (v j)=1)→
      ∀u:Fin N→ℝ,let U:={x|∀j,q j (x-g (a+e • x))≤u j}
        |P.real U-Λ.real U|≤(∫z:EV p,‖z‖^k ∂gaussianVec p)/(n:ℝ)^k +
           (N:ℝ)*(3*K*((1+(L:ℝ))*c*(Real.sqrt G*(τ/(n:ℝ)^order))*(n:ℝ))):=by
  obtain ⟨K,kp,reg⟩:=deep_fitted_cdfs order G gN bp rp rr ap zp B0 g gd L lip M R δ M0 dp bound cut sm
  refine ⟨K,kp,?_⟩
  intro n m μ _ h hp hs ml mh Db supp cent gap c laws ν P Λ N k a e ep es q v qn vn qv u U
  have np:0<n:=by
    by_contra! hn
    have z:n=0:=by omega
    subst n;norm_num at hs
  have gp:0<G:=by omega
  let σ:=τ/(n:ℝ)^order
  have sp:0<σ:=by dsimp [σ];positivity
  have cp:0<c:=by dsimp [c];positivity
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  have geq:sumGroups ν=noised (sumGroups laws) (Real.sqrt G*σ):=group_gaussian_coupling laws σ sp.le
  let f:=fun x:EV p=>x-g (a+e • x)
  have fl:LipschitzWith (1+L) f:=residual_lipschitz g L lip a e (by linarith)
  have smooth(j:Fin N)(r t:ℝ):|((noised (sumGroups laws) (Real.sqrt G*σ)).map (fun y=>c • y)).real {z|q j (f z)≤r}-
      ((noised (sumGroups laws) (Real.sqrt G*σ)).map (fun y=>c • y)).real {z|q j (f z)≤t}|≤K*|r-t|:=by
    rw [←geq];exact reg n m μ hp hs ml mh Db supp cent gap a e ep es (q j) (v j) (vn j) (qv j) r t
  have val:=coupled_faces (sumGroups laws) n k np (Real.sqrt G*σ) c (by positivity) cp f (1+L) (by positivity) fl q qn u K kp smooth
  rw [←geq,Fintype.card_fin] at val
  exact val
end SelfNormalized.EmpiricalOrdinary.AnyBand
