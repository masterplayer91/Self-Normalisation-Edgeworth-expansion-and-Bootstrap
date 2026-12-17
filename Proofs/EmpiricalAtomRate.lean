import OrderedEmpiricalLaw
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalTube
open Experiments EmpiricalJitterRoot Specification EmpiricalCalibration
variable {n p:ℕ}[NeZero n][NeZero p]
theorem root_support (s:Target)(x:Rows n p):|maximum s x|≤sqrt n:=by
  obtain ⟨j,_,att⟩:=Finset.exists_mem_eq_sup' (s:=univ) univ_nonempty (fun j=>coordScore s (component x j))
  change |univ.sup' univ_nonempty _|≤_
  rw [att]
  have c:|component x j|≤sqrt n:=by
    change |(∑i,x i j)/length (fun i=>x i j)|≤_
    by_cases z:length (fun i=>x i j)=0
    · simp [z,sqrt_nonneg]
    have lp:0<length (fun i=>x i j):=lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm z)
    rw [abs_div,abs_of_pos lp,div_le_iff₀ lp]
    exact normsum (fun i=>x i j)
  cases s <;>simpa [coordScore] using c

/-- A sample-specific, quantitative strict/inclusive correction at the
observed sample itself. Polynomial B and inverse-polynomial h require a
polynomial frequency cutoff D. Taking h=n^(-K-1)/B^3 gives an n^(-K)
leading term and two exponentially decreasing terms times a polynomial. -/
theorem fitted_jump_rate (s:Target)(x:Rows n p){b D ρ B h:ℝ}
    (bp:0<b)(Dlo:2*b≤D)(rlo:0≤ρ)(rhi:ρ<1)
    (gap:∀(j:Fin p)(u:Plane),b≤‖u‖→‖u‖≤D→‖charFun (liftLaw (fitted x) j) u‖≤ρ)
    (B1:1≤B)(bounded:∀i,‖centered x i‖≤B)(hp:0<h)(hs:h≤1)
    (cut:1≤(3*B*h)*D):
    let c:=(1-ρ^2)/(8*b^2)
    empirical x {y|maximum s y≤maximum s x}-leftRank s x ≤
      4*p*exp 1*(9*(n:ℝ)*B^3*h/c+(n:ℝ)*B/h*(exp (-c*n*b^2)+2*exp (-(n:ℝ)/2))):=by
  intro c
  let t:=maximum s x
  let r:=3*B*h
  have np:0<n:=NeZero.pos n
  have n1:(1:ℝ)≤n:=by exact_mod_cast np
  have n0:(0:ℝ)≤n:=Nat.cast_nonneg _
  have sqn:0≤sqrt (n:ℝ):=sqrt_nonneg _
  have sqle:sqrt (n:ℝ)≤n:=by rw [Real.sqrt_le_iff];exact ⟨n0,by nlinarith [mul_nonneg n0 (sub_nonneg.mpr n1)]⟩
  have bPos:0<B:=by linarith
  have rp:0<r:=by dsimp [r];positivity
  have cPos:0<c:=by dsimp only [c];apply div_pos _ (by positivity);nlinarith [mul_pos (sub_pos.mpr rhi) (show 0<1+ρ by linarith)]
  have w:0*(sqrt n*B)+(|t|+2*(sqrt n*B))*h≤sqrt n*r:=by
    rw [zero_mul,zero_add]
    have m1:=root_support s x
    have m2:=mul_le_mul_of_nonneg_right (show (1:ℝ)≤B by exact B1) sqn
    dsimp only [r,t]; nlinarith [mul_nonneg (sub_nonneg.mpr m1) hp.le,mul_nonneg (sub_nonneg.mpr m2) hp.le]
  have go:=maximum_window (fitted x) s np bp Dlo rlo rhi gap bPos.le (fitted_bounded x bounded) hp rp (show (0:ℝ)≤0 from le_rfl) w
  have J:{y:Rows n p|maximum s y=t}={y:Rows n p| |maximum s y-t|≤0}:=by ext y;simp [sub_eq_zero]
  rw [rank_jump]
  change (Measure.pi _).real {y:Rows n p|maximum s y=t}≤_
  rw [J]
  apply go.trans
  have mulB:1≤(n:ℝ)*B:=one_le_mul_of_one_le_of_one_le n1 B1
  have fBound:((⌊sqrt n*B/h⌋₊+1:ℕ):ℝ) ≤ 2*((n:ℝ)*B/h):=by
    rw [Nat.cast_add,Nat.cast_one]
    have fl:=(Nat.floor_le (div_nonneg (mul_nonneg sqn bPos.le) hp.le))
    have bd':sqrt n*B/h≤(n:ℝ)*B/h:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sqle bPos.le) hp.le
    have bd'':1≤(n:ℝ)*B/h:=(le_div_iff₀ hp).2 (by simpa only [one_mul] using hs.trans mulB)
    linarith
  have ec:exp (-(r^2/2)*(D*sqrt n)^2)≤exp (-(n:ℝ)/2):=by
    apply exp_le_exp.mpr
    have pow:1≤(r*D)^2:=one_le_pow₀ cut
    have a:=mul_le_mul_of_nonneg_right pow n0
    rw [mul_pow D,Real.sq_sqrt n0]
    rw [mul_pow] at a;linarith
  have Rnon:0≤r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2):=by positivity
  have bnd:=mul_le_mul_of_nonneg_left fBound (show 0≤2*(p:ℝ) by positivity)
  calc 2*p*(⌊sqrt n*B/h⌋₊+1:ℕ)*(exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(r^2/2)*(D*sqrt n)^2)))
       ≤ (2*p*(2*((n:ℝ)*B/h)))*(exp 1*(r^2/c+exp (-c*(n*b^2))+2*exp (-(n:ℝ)/2))):=by
          gcongr
       _=_:=by dsimp only [r];rw [show -c*(n*b^2)=-c*n*b^2 by ring];field_simp [hp.ne',cPos.ne'];ring

end SelfNormalized.EmpiricalTube
#print axioms SelfNormalized.EmpiricalTube.fitted_jump_rate
