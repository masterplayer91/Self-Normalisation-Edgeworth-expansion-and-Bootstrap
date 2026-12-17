import SixthMomentBudget
open MeasureTheory Real Set
noncomputable section
namespace SelfNormalized.BootstrapInterpolation

/-- Exact interpolation costs for the retained one-, two- and three-defect
remainders: degrees 6, (3,5), (4,4), and (3,3,4). The sixth moment occurs
linearly in every bound. -/
theorem retained_interpolation {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω) (W:Ω→ℝ)
    (wp:∀x,0≤W x)(wi:∀k:ℕ,k≤6→Integrable (fun x=>W x^k) μ):
    let M:=fun k:ℕ=>∫x,W x^k ∂μ
    M 4^2 ≤ M 2*M 6 ∧ M 3*M 5 ≤ M 2*M 6 ∧ M 3^2*M 4 ≤ (M 2)^2*M 6 := by
  intro M
  have pos(k):0≤M k:=integral_nonneg fun x=>pow_nonneg (wp x) k
  have cs(i j:ℕ)(i0:i+i≤6)(j0:j+j≤6)(u:i+j≤6):
      M (i+j)^2 ≤ M (i+i)*M (j+j):=by
    have h:=mixed_square μ (fun x=>W x^i) (fun x=>W x^j)
      (by simpa only [←pow_mul,show i*2=i+i by omega] using wi (i+i) i0)
      (by simpa only [pow_add] using wi (i+j) u)
      (by simpa only [←pow_mul,show j*2=j+j by omega] using wi (j+j) j0)
    simpa only [←pow_add,←pow_mul,show i*2=i+i by omega,show j*2=j+j by omega] using h
  have m4:=cs 1 3 (by decide) (by decide) (by decide)
  have m3:=cs 1 2 (by decide) (by decide) (by decide)
  have m5:=cs 2 3 (by decide) (by decide) (by decide)
  change M 4^2≤M 2*M 6 at m4
  change M 3^2≤M 2*M 4 at m3
  change M 5^2≤M 4*M 6 at m5
  refine ⟨m4,?_,?_⟩
  · have z:=mul_le_mul m3 m5 (sq_nonneg _) (mul_nonneg (pos 2) (pos 4))
    have b:=mul_le_mul_of_nonneg_left m4 (mul_nonneg (pos 2) (pos 6))
    apply (sq_le_sq₀ (mul_nonneg (pos _) (pos _)) (mul_nonneg (pos _) (pos _))).1
    nlinarith only [z,b]
  · have z:=mul_le_mul_of_nonneg_right m3 (pos 4)
    have b:=mul_le_mul_of_nonneg_left m4 (pos 2)
    nlinarith only [z,b]

/-- The combinatorics of the Taylor costs after multiplication by the
actual binomial replacement counts. No asymptotic conversion is used. -/
theorem retained_sixth_budget {n:ℕ}[NeZero n]{h A B C D E:ℝ}
    (hp:0≤h)(sc:(n:ℝ)*h^2=1)(ap:0≤A)(bp:0≤B)(cp:0≤C)(dp:0≤D)(ep:0≤E)
    (u:C^2≤ A*E)(v:B*D≤A*E)(w:B^2*C≤A^2*E):
    (n:ℝ)*h^6*E ≤ E/(n:ℝ)^2 ∧
    (n.choose 2:ℝ)*h^8*(B*D+C^2+D*B) ≤ (3*A)*E/(n:ℝ)^2 ∧
    (n.choose 3:ℝ)*h^10*(C*B*B+B*C*B+B*B*C) ≤ (3*A^2)*E/(n:ℝ)^2 := by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have choose(k:ℕ):(n.choose k:ℝ)≤(n:ℝ)^k:=by exact_mod_cast Nat.choose_le_pow n k
  have id (k:ℕ):(n:ℝ)^k*h^(2*k)=1:=by rw [pow_mul,←mul_pow,sc,one_pow]
  have n3:=id 3;have n4:=id 4;have n5:=id 5
  change (n:ℝ)^3*h^6=1 at n3
  change (n:ℝ)^4*h^8=1 at n4
  change (n:ℝ)^5*h^10=1 at n5
  refine ⟨?_,?_,?_⟩
  · rw [le_div_iff₀ (sq_pos_of_pos np)]
    calc (n:ℝ)*h^6*E*n^2=E*((n:ℝ)^3*h^6):=by ring
         _ ≤ E:=by rw [n3,mul_one]
  · rw [le_div_iff₀ (sq_pos_of_pos np)]
    have mult:=mul_le_mul_of_nonneg_right (choose 2) (show 0≤h^8*(B*D+C^2+D*B)*n^2 by positivity)
    apply (show (n.choose 2:ℝ)*h^8*(B*D+C^2+D*B)*n^2≤(n:ℝ)^4*h^8*(B*D+C^2+D*B) by linarith only [mult]).trans
    rw [n4,one_mul];nlinarith only [u,v]
  · rw [le_div_iff₀ (sq_pos_of_pos np)]
    have mult:=mul_le_mul_of_nonneg_right (choose 3) (show 0≤h^10*(C*B*B+B*C*B+B*B*C)*n^2 by positivity)
    apply (show (n.choose 3:ℝ)*h^10*(C*B*B+B*C*B+B*B*C)*n^2≤(n:ℝ)^5*h^10*(C*B*B+B*C*B+B*B*C) by linarith only [mult]).trans
    rw [n5,one_mul];nlinarith only [w]
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.retained_interpolation
#print axioms SelfNormalized.BootstrapInterpolation.retained_sixth_budget
