import OrdinaryCenteredConstants
import OrdinaryRawComparison
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

theorem foldBudget_linear (p:ℕ){h M:ℝ}(hp:0≤h)(h1:h≤1)(pM:0≤(p:ℝ)*M)(reg:h*(1+(p:ℝ)*M)≤1):
    foldBudget p M h ≤(4*(p:ℝ)^2+4*p+1)*(h*(1+(p:ℝ)*M)):=by
  let J:=1+(p:ℝ)*M;let d:=h*J
  change d≤1 at reg
  have m0:0≤d:=by dsimp [d,J];positivity
  have hj:h*((p:ℝ)*M)≤d:=by dsimp [d,J];nlinarith only [hp]
  have hv:h≤d:=by dsimp [d,J];nlinarith only [mul_nonneg hp pM]
  have hs:h^2≤d:=by nlinarith only [mul_le_mul_of_nonneg_left h1 hp,hv]
  have q1:(h*((p:ℝ)*M))^2≤d:=by
    calc _≤d^2:=pow_le_pow_left₀ (mul_nonneg hp pM) hj 2
         _≤d:=by nlinarith only [mul_le_mul_of_nonneg_left reg m0]
  have hsj:h^2*((p:ℝ)*M)≤d:=by nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) pM,hj]
  have q2:(h^2*((p:ℝ)*M))^2≤d:=by
    calc _≤d^2:=pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) pM) hsj 2
         _≤d:=by nlinarith only [mul_le_mul_of_nonneg_left reg m0]
  dsimp only [foldBudget]
  change _≤(4*(p:ℝ)^2+4*p+1)*d
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hj q1) (sq_nonneg (p:ℝ)),
    mul_le_mul_of_nonneg_left (add_le_add hs q2) (Nat.cast_nonneg p),show h*(1+p*M)=d from rfl]

private theorem twoFold_raw_rate {p:ℕ}[NeZero p](T:ℝ)(T0:0≤T):
    ∃C:ℝ,0<C ∧ ∀{m k:ℕ}(P:RowLaw p){M h:ℝ},standardRows P→momentBound P 3 M→0<h→h≤1→
      ((m+k:ℕ):ℝ)*h^2=1→0<m→0<k→1/3≤(m:ℝ)*h^2→1/3≤(k:ℝ)*h^2→
      ∀t:ℝ,|t|≤T→
      let μ:=(P:Measure (Vec p));let D:=Measure.pi (fun _:Fin (m+k)=>μ);let Y:=faceRow P (rawCoeff t) h
      |D.real {z|maximum .upper z≤t}-D.real {z|∀j,h*(∑i,Y (z i) j)≤t}|≤C*(h*(1+(p:ℝ)*M)):=by
  let A:=(p:ℝ)^2*T
  let Q:=1+4*A+4*A^2
  let F:=4*(p:ℝ)^2+4*p+1
  let R:=4*(4*(1+A)^3+1)
  let G:=2*sqrt (Real.pi/((1/3:ℝ)*(1/2)/4))
  let C:=4*Q+1+64*F+(p:ℝ)*(8*G*T*F+2*G*(sqrt 2+32*R))
  have a0:0≤A:=by dsimp [A];positivity
  have q0:1≤Q:=by dsimp [Q];nlinarith only [a0,sq_nonneg A]
  have f0:0≤F:=by dsimp [F];positivity
  have r0:0≤R:=by dsimp [R];positivity
  have g0:0≤G:=by dsimp [G];positivity
  have Cmin:4*Q≤C:=by dsimp only [C];linarith only [f0,mul_nonneg (Nat.cast_nonneg p) (by positivity:0≤8*G*T*F+2*G*(sqrt 2+32*R))]
  refine ⟨C,(show 0<4*Q by linarith only [q0]).trans_le Cmin,?_⟩
  intro m k P M h std mom hp h1 norm mp kp mh kh t bt μ D Y
  letI:IsProbabilityMeasure μ:=P.2
  letI:IsProbabilityMeasure D:=Measure.pi.instIsProbabilityMeasure _
  let J:=1+(p:ℝ)*M
  let d:=h*J
  have pm:0≤(p:ℝ)*M:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) _)).trans (sup_third P mom).2
  have j1:1≤J:=by dsimp only [J];linarith
  have d0:0≤d:=mul_nonneg hp.le (zero_le_one.trans j1)
  by_cases small:4*Q*d≤1
  · let b:=fun j:Fin p=>∫x,Y x j ∂μ
    let v:=fun j:Fin p=>∫x,(Y x j-b j)^2 ∂μ
    have coeff(j i l:Fin p):|rawCoeff t j i l|≤T:=by
      unfold rawCoeff;split_ifs <;> (simp only [abs_div,abs_zero,abs_of_pos (by norm_num:0<(2:ℝ))];linarith)
    have reg:=faceRow_regular P std mom hp h1 T0 (rawCoeff t) coeff small
    have raw:=raw_comparison P std mom hp norm (by norm_num:0<(1/32:ℝ)) (le_refl (1/32))
      (by norm_num:0<(1/3:ℝ)) mp kp mh kh t b v reg
    let Q₀:=(Measure.pi (fun _:Fin m=>μ)).prod (Measure.pi (fun _:Fin k=>μ))
    have eqn:D.real {z|∀j,h*(∑i,Y (z i) j)≤t}=
      Q₀.real {z:Rows m p×Rows k p|∀j,h*(∑i,Y (z.1 i) j)+h*(∑i,Y (z.2 i) j)≤t}:=by
      have map:Measure.map (glue (X:=Vec p) m k) Q₀=D:=(glue_preserves μ m k).map_eq
      rw [←map];simp only [Measure.real,(glue m k).measurableEmbedding.map_apply]
      congr 2;ext z;change (∀j,h*(∑i,Y (glue _ _ z i) j)≤t)↔_
      apply forall_congr';intro j;rw [sum_glue z (fun y=>Y y j),mul_add]
    rw [eqn]
    apply raw.trans
    have d1:d≤1:=by nlinarith only [small,mul_le_mul_of_nonneg_right q0 d0]
    have bud:=foldBudget_linear p hp.le h1 pm d1
    change foldBudget p M h≤F*d at bud
    have a:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bud (abs_nonneg t)) (mul_nonneg (by norm_num:0≤(8:ℝ)) g0)
    have bT:=mul_le_mul_of_nonneg_right bt (mul_nonneg f0 d0)
    have bb:=mul_le_mul_of_nonneg_left bT (mul_nonneg (by norm_num:0≤(8:ℝ)) g0)
    have scaled:h*(sqrt 2+32*(R*J))≤d*(sqrt 2+32*R):=by dsimp only [d];nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left j1 (sqrt_nonneg 2)) hp.le]
    have ins:8*G*|t| *foldBudget p M h+2*G*h*(sqrt 2+32*(R*J))≤d*(8*G*T*F+2*G*(sqrt 2+32*R)):=by
      nlinarith only [a,bb,mul_le_mul_of_nonneg_left scaled (mul_nonneg (by norm_num:0≤(2:ℝ)) g0)]
    change h*((p:ℝ)*M)+2*(foldBudget p M h)/(1/32)+(p:ℝ)*(8*G*|t| *foldBudget p M h+2*G*h*(sqrt 2+32*(R*J)))≤C*d
    have hd:h*((p:ℝ)*M)≤d:=by dsimp [d,J];nlinarith only [hp.le]
    dsimp only [C]
    rw [show 2*foldBudget p M h/(1/32)=64*foldBudget p M h by ring]
    nlinarith only [hd,bud,mul_le_mul_of_nonneg_left ins (Nat.cast_nonneg p),mul_nonneg (zero_le_one.trans q0) d0]
  · have lhs (E F:Set (Rows (m+k) p)):|D.real E-D.real F|≤1:=abs_le.mpr
      ⟨by linarith only [measureReal_le_one (μ:=D) (s:=F),measureReal_nonneg (μ:=D) (s:=E)],
       by linarith only [measureReal_le_one (μ:=D) (s:=E),measureReal_nonneg (μ:=D) (s:=F)]⟩
    exact (lhs _ _).trans ((lt_of_not_ge small).le.trans (mul_le_mul_of_nonneg_right Cmin d0))

/-- Uniform ordinary self-normalized CDF reduction for every finite parent,
even a completely atomic parent. No Cramér or smoothness assumption. The
constant multiplying the third moment is independent of the parent and n. -/
theorem raw_rate (p:ℕ)[NeZero p](T:ℝ)(T0:0≤T):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)[NeZero n](P:RowLaw p){M:ℝ},standardRows P→momentBound P 3 M→
      ∀t:ℝ,|t|≤T→
      let h:=(sqrt (n:ℝ))⁻¹;let μ:=(P:Measure (Vec p));let D:=Measure.pi (fun _:Fin n=>μ)
      |D.real {z|maximum .upper z≤t}-D.real {z|∀j,h*(∑i,faceRow P (rawCoeff t) h (z i) j)≤t}|≤C*(h*(1+(p:ℝ)*M)):=by
  obtain ⟨C,Cp,main⟩:=twoFold_raw_rate (p:=p) T T0
  refine ⟨max C 1,lt_of_lt_of_le Cp (le_max_left _ _),?_⟩
  intro n inst P M std mom t bt h μ D
  letI:IsProbabilityMeasure μ:=P.2
  letI:IsProbabilityMeasure D:=Measure.pi.instIsProbabilityMeasure _
  have pm:0≤(p:ℝ)*M:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) _)).trans (sup_third P mom).2
  have n1:1≤n:=NeZero.one_le
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hs:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have d0:0≤h*(1+(p:ℝ)*M):=by positivity
  by_cases small:n=1
  · have hOne:h=1:=by simp [h,small]
    rw [hOne,one_mul]
    have ub:∀(E F:Set (Rows n p)),|D.real E-D.real F|≤1:=fun E F=>abs_le.mpr
      ⟨by linarith only [measureReal_nonneg (μ:=D) (s:=E),measureReal_le_one (μ:=D) (s:=F)],
       by linarith only [measureReal_nonneg (μ:=D) (s:=F),measureReal_le_one (μ:=D) (s:=E)]⟩
    apply (ub _ _).trans
    have c:=le_max_right C 1
    nlinarith only [c,mul_nonneg (zero_le_one.trans c) pm]
  · let m:=n/2;let k:=n-m
    have add:m+k=n:=by dsimp [m,k];omega
    have mp:0<m:=by dsimp [m];omega
    have kp:0<k:=by dsimp [m,k];omega
    have ratio(s:ℕ)(sn:n≤3*s):1/3≤(s:ℝ)*h^2:=by
      have cmp:(n:ℝ)≤3*(s:ℝ):=by exact_mod_cast sn
      nlinarith only [mul_le_mul_of_nonneg_right cmp (sq_nonneg h),hs]
    have mh:=ratio m (by dsimp [m];omega)
    have kh:=ratio k (by dsimp [m,k];omega)
    have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (by exact_mod_cast n1:(1:ℝ)≤(n:ℝ)))
    have all:{n:ℕ}→(hp:n=m+k)→
      let D:=Measure.pi (fun _:Fin n=>μ);|D.real {z|maximum .upper z≤t}-D.real {z|∀j,h*(∑i,faceRow P (rawCoeff t) h (z i) j)≤t}|≤C*(h*(1+(p:ℝ)*M)):=by
      intro n eqn;subst n;exact main P std mom hp h1 (by rwa [add]) mp kp mh kh t bt
    exact (all add.symm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) d0)
end SelfNormalized.OrdinaryCLT
