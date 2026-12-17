import RawCubeGaussianPerturbation
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped NNReal
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open EmpiricalOrdinary EmpiricalOrdinary.AnyBand Specification PositiveScalar
/-- The actual raw lifted cube of a retained block differs from its Gaussian
smoothed version by O(n^-7), uniformly in the numerator and scatter offsets.
The proof uses a bounded row component and its finite Cramér annulus up to
n^16. It applies in particular to a retained finite empirical law. -/
theorem raw_cube_retained_desmoothing (p:ℕ){k:ℕ}[NeZero k](G:ℕ)(kg:k+1<G)
    {b ρ α τ B T:ℝ} (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ap:0<α)(tp:0<τ)(Bp:0<B)(T0:0≤T):
    ∃K:ℝ,0<K ∧ ∀(n:ℕ)(m:Fin G→ℕ)(μ:Measure (EV k))[IsProbabilityMeasure μ]{h:ℝ},
    0<h→(n:ℝ)*h^2=1→(∀i,α*(n:ℝ)≤(m i:ℝ))→(∀i,m i≤n)→2*b≤(n:ℝ)^16→
    (∀ᵐx ∂μ,∀i,|x i|≤B)→(∀i,∫x,x i ∂μ=0)→
    (∀w:EV k,b≤‖w‖→‖w‖≤(n:ℝ)^16→‖charFun μ w‖≤ρ)→
    let laws:=fun i=>groupLaw μ (m i) h
    let ν:=fun i=>noised (laws i) (τ/(n:ℝ)^15)
    ∀(u s:Fin p→EV k→L[ℝ]ℝ)(v:Fin p→EV k), (∀j,‖u j‖≤1)→(∀j,‖s j‖≤1)→(∀j,‖v j‖≤1)→
    (∀j,u j (v j)=1)→(∀j,s j (v j)=0)→∀(a b':Vec p){t:ℝ},|t|≤T→
    let A:={y:EV k|liftedCube t (fun j=>a j+u j y) (fun j=>b' j+s j y)}
    |(sumGroups laws).real A-(sumGroups ν).real A|≤K/(n:ℝ)^7:=by
  obtain ⟨C,cp,regs⟩:=finite_band_set_translations (k:=k) 15 G kg bp r0 r1 ap tp Bp
  let W:=sqrt G*τ
  have gp:0<(G:ℝ):=by exact_mod_cast (by omega:0<G)
  have wp:0<W:=mul_pos (sqrt_pos.mpr gp) tp
  let I:=∫z:EV k,‖z‖^7 ∂gaussianVec k
  have i0:0≤I:=integral_nonneg (fun z=>pow_nonneg (norm_nonneg _) _)
  let K:=1+I+(p:ℝ)*2*(3*C)*(W+T*sqrt W)
  have Kp:0<K:=by dsimp only [K];positivity
  refine ⟨K,Kp,?_⟩
  intro n m μ _ h hp scale ml mu band cap mean gap laws ν u s v un sn vn uv sv a b' t tb A
  have np:0<n:=by
    by_contra! hz
    have q:n=0:=by omega
    simp [q] at scale
  have npos:0<(n:ℝ):=by exact_mod_cast np
  have n1:1≤(n:ℝ):=by exact_mod_cast np
  let σ:=sqrt G*(τ/(n:ℝ)^15)
  have sig:0<σ:=by dsimp only [σ];positivity
  let d:=σ*n
  have de:d=W/(n:ℝ)^14:=by dsimp only [d,σ,W];field_simp;ring
  have root:sqrt d=sqrt W/(n:ℝ)^7:=by
    rw [de,Real.sqrt_div wp.le,show (n:ℝ)^14=((n:ℝ)^7)^2 by ring,Real.sqrt_sq (pow_nonneg npos.le 7)]
  have D:d+|t| * sqrt d ≤ (W+T*sqrt W)/(n:ℝ)^7:=by
    rw [root,de,add_div]
    apply add_le_add
    · exact div_le_div_of_nonneg_left wp.le (pow_pos npos 7) (pow_le_pow_right₀ n1 (by decide))
    · calc |t| * (sqrt W/(n:ℝ)^7)≤T*(sqrt W/(n:ℝ)^7):=mul_le_mul_of_nonneg_right tb (by positivity)
           _=_:=by ring
  letI(i:Fin G):IsProbabilityMeasure (laws i):=groupProbability μ (m i) h
  have geq:sumGroups ν=noised (sumGroups laws) σ:=group_gaussian_coupling laws _ (by positivity)
  have reg:=regs n m μ hp scale ml mu band cap mean gap
  change ∀A:Set (EV k),MeasurableSet A→∀z z':EV k,|(sumGroups ν).real {x|z+x∈A}-(sumGroups ν).real {x|z'+x∈A}|≤C*‖z-z'‖ at reg
  rw [geq] at reg ⊢
  have main:=coupled_lifted_cube (sumGroups laws) n 7 np sig cp reg u s a b' t v un sn vn uv sv
  change |(sumGroups laws).real A-(noised (sumGroups laws) σ).real A|≤I/(n:ℝ)^7+p*2*(3*C*(d+|t| *sqrt d)) at main
  apply main.trans
  calc _ ≤ I/(n:ℝ)^7+p*2*(3*C*((W+T*sqrt W)/(n:ℝ)^7)):=by
         apply add_le_add_left _;apply mul_le_mul_of_nonneg_left _ (by positivity);exact mul_le_mul_of_nonneg_left D (by positivity)
       _=(I+p*2*(3*C)*(W+T*sqrt W))/(n:ℝ)^7:=by ring
       _≤_:=div_le_div_of_nonneg_right (by dsimp only [K];linarith) (pow_nonneg npos.le _)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.raw_cube_retained_desmoothing
