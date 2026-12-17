import OrdinaryConditionalCutoff
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian EmpiricalMoments

theorem regular_scale {p m k:ℕ}[NeZero p](P:RowLaw p)(std:standardRows P){h r:ℝ}
    (hp:0<h)(hs:((m+k:ℕ):ℝ)*h^2=1)(rp:0<r)(rb:r≤1/32)(z:Rows m p×Rows k p)(safe:z∉badFit P h r):
    let x:=glue m k z
    ‖fittedMean x‖≤1 ∧ (∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2) ∧
    h*conditionalBudget x≤(1+64*(p:ℝ))*(foldWidth P h z.1+foldWidth P h z.2):=by
  intro x
  have ⟨uu,small,_,means,_,diag,third⟩:=regular_fit (M:=0) P std hp hs rp rb z safe
  have n0:((m+k:ℕ):ℝ)≠0:=by intro n;rw [n,zero_mul] at hs;norm_num at hs
  have inv:((m+k:ℕ):ℝ)⁻¹=h^2:=by rw [inv_eq_one_div,div_eq_iff n0,mul_comm];exact hs.symm
  constructor
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr;intro i
    have ma:‖fittedMean x i‖=|rawMean h x i|:=by dsimp [fittedMean,rawMean];simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,inv,Real.norm_eq_abs]
    rw [ma];have comp:=sqrt_le_sqrt (means i);rw [sqrt_sq_eq_abs] at comp
    exact comp.trans (by simpa using sqrt_le_sqrt (by linarith only [small,rb]:2*(foldWidth P h z.1+foldWidth P h z.2)≤1))
  constructor
  · intro j
    obtain ⟨d,_,d2,_,du⟩:=diag j
    have idt:=inSample_raw h hs x j j
    change rawSecond h x j j≤2 at d2
    have rd:inSample x j j≤2:=by nlinarith only [idt,d2,sq_nonneg (rawMean h x j)]
    have s2:sqrt (inSample x j j)≤2:=by calc
      _≤sqrt (4:ℝ):=sqrt_le_sqrt (by linarith only [rd])
      _=2:=by rw [show (4:ℝ)=2^2 by norm_num,sqrt_sq (by norm_num)]
    have s0:0<sqrt (inSample x j j):=sqrt_pos.mpr (by linarith only [d])
    refine ⟨?_,(le_abs_self _).trans du⟩
    dsimp only [varianceScale];rw [inv_eq_one_div,le_div_iff₀ s0];linarith only [s2]
  · let M:=h^2*∑i,‖x i‖^3
    have p0:0≤(p:ℝ):=Nat.cast_nonneg p
    have m0:0≤M:=by unfold M;positivity
    have d:=mul_le_mul_of_nonneg_left third (by positivity:0≤1+64*(p:ℝ))
    dsimp only [conditionalBudget];rw [inv]
    change h*(1+((p:ℝ)*64)*M)≤_
    apply le_trans _ d;change h*(1+((p:ℝ)*64)*M)≤(1+64*(p:ℝ))*(h*(1+M))
    nlinarith only [mul_nonneg hp.le m0,mul_nonneg hp.le p0]

def outerLinear {p:ℕ}[NeZero p](η M κ K V:ℝ):Prop:=
  ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ K→
  ∀a∈Icc η (1-η),
    |linearCDF (n:=n) P (fitL (correl P) a) (upperScatterRadius (correl P,a))-a|≤V*(sqrt (n:ℝ))⁻¹

def conditionalLinear {p:ℕ}[NeZero p](η M κ K V:ℝ):Prop:=
  ∀(n:ℕ)[NeZero n](P:RowLaw p),standardRows P→momentBound P 3 M→spectralBounds P κ K→
    let μ:=(P:Measure (Vec p));let h:=(sqrt (n:ℝ))⁻¹
    ∃Z:Set (Rows n p),(Measure.pi (fun _:Fin n=>μ)).real Z≤V*h ∧ ∀x∉Z,
      let Q:=standardizedFitted x (varianceScale x);let A:=sampleFactor x
      ‖fittedMean x‖≤1→(∀j,1/2≤varianceScale x j ∧ varianceScale x j≤2)→
      (∀j,1/4 ≤ inSample x j j)→spectralBounds Q (κ/2) (K+κ/2)→
      ∀b∈Icc (η/2) (1-η/2),let t:=critical A false b
        |linearCDF (n:=n) Q (rawCoeff t) t-diagonalCdf A false t|≤V*(h*conditionalBudget x)

end SelfNormalized.OrdinaryCLT
