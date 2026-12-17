import FixedOneTilt
import FixedInversion
import FixedFrozenReference
noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset Set
open Specification Experiments CutProjection RowCoefficient OperatorCylinder
open ProjectedSandwich (event)
open scoped BigOperators Topology symmDiff

/-- Replacing all native scalar cutoffs by the cutoff of the largest face in an
affine orthant costs exactly the fixed-dimensional q-moment remainder. -/
theorem native_common_rate {p:ℕ} {M κ K:ℝ}(m0:0≤M)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0≤C ∧ ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(j:Fin p)(t:Vec p)(str:Fin p→Bool)(q:ℝ),
      3≤q→q≤4→momentBound P q M→standardRows P→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      (∀i,0≤t i ∧ t i≤t j)→1+t j≤(n:ℝ)^(1/64:ℝ)→
      let H:=1+t j;let r:=(sqrt n)⁻¹;let τ:=(r*H)⁻¹
      let native:=fun i=>(r*(1+t i))⁻¹
      let f:=fun x:Rows n p=>fun l=>∑i,tangentVector native t r (x i) l
      (Measure.pi fun _:Fin n=>(P:Measure (Vec p))).real ({x|f x∈event str t} ∆ {x|tangentSample τ r t x∈event str t}) ≤ C*(n:ℝ)^(1-q/2):=by
  obtain ⟨B,B1,btilt⟩:=largest_tilt p m0 kp Kp
  let C:=(p:ℝ)*M*B*exp 2*((12:ℕ).factorial*exp 1)
  have Bp:0<B:=by linarith
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [btilt,eventually_ge_atTop 1] with n mgf n1
  intro P A j t str q q3 q4 mom std spec fac tn hmax
  cases n with
  | zero=>omega
  | succ m=>
    intro H r τ native f
    let N:ℝ:=(m+1:ℕ)
    have nn:1≤N:=by dsimp [N];exact_mod_cast n1
    have np:0<N:=by linarith
    have h1:1≤H:=by dsimp [H];linarith [(tn j).1]
    have hp:0<H:=by linarith
    have rp:0<r:=by dsimp [r];positivity
    have sc:r*H*τ=1:=mul_inv_cancel₀ (mul_pos rp hp).ne'
    have s1:1≤τ:=by
      apply (one_le_inv₀ (mul_pos rp hp)).mpr
      have up:H≤sqrt (m+1:ℕ):=hmax.trans (by rw [sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le nn (by norm_num))
      exact (mul_le_mul_of_nonneg_left up rp.le).trans_eq (inv_mul_cancel₀ (sqrt_pos.mpr np).ne')
    have tp:0<τ:=by linarith
    let μ:Measure (Vec p):=P
    let a:=∫x,exp (tangentVector native t r x j) ∂μ
    have a0:0≤a:=integral_nonneg (fun _=>(exp_pos _).le)
    have az:a^(m+1)≤B*H^8:=mgf P A j (t j) H q q3 q4 mom std spec fac (tn j).1 (by dsimp [H];linarith) h1 hmax
    let a':=max 1 a
    have aa:1≤a':=le_max_left ..
    have ap:0<a':=by linarith
    have ma:a'^m≤B*H^8:=by
      apply (pow_le_pow_right₀ aa (Nat.le_succ m)).trans
      by_cases ah:1≤a
      · simpa only [a',max_eq_right ah] using az
      · rw [show a'=1 from max_eq_left (le_of_not_ge ah),one_pow]
        exact one_le_mul_of_one_le_of_one_le B1 (one_le_pow₀ h1)
    let L:=log a'
    have lift:a≤exp L:=by dsimp only [L];rw [exp_log ap];exact le_max_right ..
    have charge:exp (m*L+2-t j)≤ B*H^8*exp 2*exp (-t j):=by
      dsimp only [L];rw [sub_eq_add_neg,exp_add,exp_add,exp_nat_mul,exp_log ap];gcongr
    have ev:=native_to_common (m:=m) P native t j (event str t) rp h1 s1 sc (tn j).1 (show t j≤H by dsimp [H];linarith)
      (show native j=τ from rfl) (fun i=>inv_anti₀ (mul_pos rp (show 0<1+t i by linarith [(tn i).1])) (mul_le_mul_of_nonneg_left (by dsimp [H];linarith [(tn i).2]) rp.le))
      (fun x hx=>by have jj:=hx j;cases h:str j <;> simp only [h,WildFourier.face,Bool.false_eq_true,↓reduceIte] at jj <;> exact le_of_lt_or_eq (by first | exact Or.inl jj | exact lt_or_eq_of_le jj))
      L lift
    let marks:=μ.real (rowMarks τ)
    have mark:=mark_bound P (by linarith : 0<q) tp mom
    have scale: N*(M/τ^q)=M*N^(1-q/2)*H^q:=by
      have rb:N*r^q=N^(1-q/2):=by
        dsimp only [r,N];rw [sqrt_eq_rpow,inv_rpow (by positivity),←rpow_mul np.le,←rpow_neg np.le]
        calc ((m+1:ℕ):ℝ)*((m+1:ℕ):ℝ)^(-(1/2*q):ℝ)=((m+1:ℕ):ℝ)^(1:ℝ)*((m+1:ℕ):ℝ)^(-(1/2*q):ℝ):=by rw [rpow_one]
             _=_:=by rw [←rpow_add np];congr 1;ring
      dsimp only [τ];rw [inv_rpow (mul_nonneg rp.le hp.le),div_inv_eq_mul,mul_rpow rp.le hp.le,←rb];ring
    have mk:N*marks≤(p:ℝ)*M*N^(1-q/2)*H^4:=by
      apply (mul_le_mul_of_nonneg_left mark np.le).trans
      have w:H^q≤H^4:=by rw [←rpow_natCast H 4];exact rpow_le_rpow_of_exponent_le h1 q4
      calc N*(p*(M/τ^q)) = p*(N*(M/τ^q)):=by ring
           _=p*M*N^(1-q/2)*H^q:=by rw [scale];ring
           _≤_:=by gcongr
    have final:=mul_le_mul mk charge (exp_pos _).le (by positivity)
    have poly:=polynomial_charge 12 hp.le (show H≤1+t j from le_rfl)
    apply ev.trans (final.trans ?_)
    change (p:ℝ)*M*N^(1-q/2)*H^4*(B*H^8*exp 2*exp (-t j))≤C*N^(1-q/2)
    have nn':0≤(p:ℝ)*M*B*exp 2*N^(1-q/2):=by positivity
    dsimp [C];nlinarith only [mul_le_mul_of_nonneg_left poly nn']

end SelfNormalized.FixedDimension
