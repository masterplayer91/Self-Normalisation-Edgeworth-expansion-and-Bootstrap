import Self_Normalized_Bootstrap
section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.ProjectedSandwich
open SelfNormalized.ShiftedInversion SelfNormalized.WildFourier

private theorem touch_bounds {x Z c E H ε : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ Z) (hh : 0 ≤ H)
    (he : 0 ≤ ε) (low : x ≤ Z*ε^2) (decay : x ≤ Z*(2*H)*exp (-(2*c)*E)) :
    x ≤ Z*(H+1)*ε*exp (-c*E) := by
  have ez : exp (-(2*c)*E) = exp (-c*E)^2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [ez] at decay
  have both := mul_le_mul low decay hx (mul_nonneg hz (sq_nonneg _))
  have co : 2*H ≤ (H+1)^2 := by nlinarith [sq_nonneg H]
  have sqb : x^2 ≤ (Z*(H+1)*ε*exp (-c*E))^2 := calc
    x^2 ≤ (Z*ε^2)*(Z*(2*H)*exp (-c*E)^2) := by simpa only [sq] using both
    _ = (Z^2*ε^2*exp (-c*E)^2)*(2*H) := by ring
    _ ≤ (Z^2*ε^2*exp (-c*E)^2)*(H+1)^2 := mul_le_mul_of_nonneg_left co (by positivity)
    _ = _ := by ring
  exact (sq_le_sq₀ hx (by positivity)).mp sqb

/-- Take an absolute polynomial approximation only inside the frequency ball.
Damping of the actual distribution and an upper bound on the separate signed symbol
then recover the relative, unsmoothed law at a mixed strict/closed orthant. -/
theorem relative_from_actual_bands {k m : ℕ}
    (P : Measure (V k)) [IsProbabilityMeasure P]
    (A R : Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (diag:∀i,R i i=1)
    (rs:∀i j,R i j=R j i) {κ K σ h d c D n ε H J:ℝ}
    (hκ:0<κ) (hK:0<K) (hs:0<σ) (hσ:σ≤1) (hd:0<d) (hh:0≤h) (hc:0<c)
    (he:0≤ε) (hH:0≤H) (hJ:0≤J) (hDn:D^2 ≤ n)
    (lo:∀z,κ*(∑i,(z i)^2)≤GaussianOrthant.bil R z z)
    (hi:∀z,GaussianOrthant.bil R z z≤K*(∑i,(z i)^2))
    (s:Fin k→Bool) (t:V k) (ht:∀i,|t i|≤h) (g : V k→ℝ)
    (hm:Measurable g) (hg:MemLp g 2 (factorLaw A)) :
    let G:=factorLaw A
    let f:=Specification.gaussianBoundary A (event s t) 0
    let M:=2*((κ⁻¹/κ)*((k:ℝ)*(h+d)^2)+(k:ℝ))
    let T (a z:V k):=transform P (fun _=>1) id a (σ⁻¹ • z)
    let S (a z:V k):=transform G g id a (σ⁻¹ • z)
    let Z (a:V k):=exp (GaussianOrthant.bil R a a/2)
    let F:=exp (-(κ⁻¹*((k:ℝ)*(h+1)^2))/2)/(sqrt (π/(K⁻¹/2)))^k
    let B:=frequencyCost k (max m k) σ c D n ((H+1)*ε) (H+J) H
    let E:=B*exp (σ^2*M/2)*(2*exp (K/2)*exp (1+κ⁻¹/2)*sqrt (π/(K⁻¹/2)))^k
    let v:=(k:ℝ)*(2*(sqrt (2*π))⁻¹*d)
    let τ:=(k:ℝ)*σ^2/d^2
    let e:=sqrt (min 1 ((k:ℝ)*(2*(sqrt (2*π))⁻¹*(2*d))))
    let normG:=sqrt (∫x,(g x)^2 ∂G)
    (∀a,(∑i,(a i)^2)≤M → Integrable (fun x=>exp (dot a x)) P ∧
        Integrable (fun x=>g x*exp (dot a x)) G ∧
        (∀z, energy σ z≤D^2 → ‖T a z-S a z‖ ≤ Z a*ε^2) ∧
        (∀z, energy σ z≤D^2 →
          ‖T a z‖ + ‖S a z‖ ≤ Z a*(2*H)*exp (-(2*c)*min (energy σ z) n)) ∧
        (∀z, D^2<energy σ z →
          ‖T a z‖ ≤ Z a*H*(1+energy σ z)^k*exp (-c*min (energy σ z) n)) ∧
        (∀z, D^2<energy σ z →
          ‖S a z‖ ≤ Z a*J*(1+energy σ z)^m*exp (-c*energy σ z))) →
    |P.real (event s t)-∫x in event s t,g x ∂G| ≤
       (E+(E*v+τ+normG*(e+τ))/F)*f := by
  intro G f M T S Z F B E v τ e normG bands
  apply law_from_physical_bounds (m:=max m k) P A R fac diag rs hκ hK hs hσ hd hh hc
    (show 0≤(H+1)*ε by positivity) (add_nonneg hH hJ) hH lo hi s t ht g hm hg
  intro a ha
  obtain ⟨pint,gint,low,decay,outerP,outerS⟩:=bands a ha
  refine ⟨pint,gint,?_,?_⟩
  · intro z inz
    have b:=decay z inz
    rw [min_eq_left (inz.trans hDn)] at b
    have i:=touch_bounds (norm_nonneg (T a z-S a z)) (exp_pos _).le hH he
      (low z inz) ((norm_sub_le ..).trans b)
    change ‖T a z-S a z‖≤Z a*((H+1)*ε)*exp (-c*energy σ z)
    calc _ ≤ Z a*(H+1)*ε*exp (-c*energy σ z) := i
         _ = _ := by ring
  · intro z ou
    let u:=energy σ z
    have u0 : 0≤u := Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have h1 : 1≤1+u := by linarith
    have kmax : (1+u)^k ≤ (1+u)^(max m k) := pow_le_pow_right₀ h1 (le_max_right _ _)
    have mmax : (1+u)^m ≤ (1+u)^(max m k) := pow_le_pow_right₀ h1 (le_max_left _ _)
    have z0 : 0 ≤ Z a := (exp_pos _).le
    have pt := outerP z ou
    have st := outerS z ou
    change ‖T a z‖ ≤ Z a*H*(1+u)^k*exp (-c*min u n) at pt
    change ‖S a z‖ ≤ Z a*J*(1+u)^m*exp (-c*u) at st
    have sb : ‖S a z‖ ≤ Z a*J*(1+u)^(max m k)*exp (-c*u) :=
      st.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mmax (mul_nonneg z0 hJ)) (exp_pos _).le)
    change ‖T a z-S a z‖ ≤ Z a*(H+J)*(1+u)^max m k*exp (-c*u)+Z a*H*(1+u)^k*exp (-c*n)
    apply (norm_sub_le ..).trans
    by_cases un : u ≤ n
    · rw [min_eq_left un] at pt
      have pb:=pt.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left kmax (mul_nonneg z0 hH)) (exp_pos _).le)
      apply (add_le_add pb sb).trans
      rw [mul_add,add_mul,add_mul]
      exact le_add_of_nonneg_right (by positivity)
    · rw [min_eq_right (le_of_not_ge un)] at pt
      have ss:=add_le_add pt sb
      rw [mul_add,add_mul,add_mul]
      linarith [show 0≤Z a*H*(1+u)^max m k*exp (-c*u) by positivity]
end SelfNormalized.ProjectedSandwich
end
end
