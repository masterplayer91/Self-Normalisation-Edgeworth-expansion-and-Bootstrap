import SelfNormalized.Section836Tensor
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ι : Type*} [Fintype ι]
variable (w : Weights ι p)
variable {b α β : ℝ} {x : Rows n p} {ω : Fin p → ℝ}
variable {l : ℝ}
def markQuad (l : ℝ) (x : Rows n p) (i : Fin n) :=
  (l/n)*w.forms.quad (x i)
def markCube (l : ℝ) (x : Rows n p) (i : Fin n) :=
  (l/n)*(√(l/n)*w.forms.cube (centered x i))
def markRadius (B l α : ℝ) (x : Rows n p) (i : Fin n) :=
  |α*markQuad w l x i| *(B^2+1)+|α*markCube w l x i| *(B^3+1)
def markCharge (B A : ℝ) := 2*A*((B^2+1)^2+16*(B^3+1)^2)

theorem marks [NeZero n] (dd : 1 ≤ D) (kn : 0 ≤ K)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (small : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b) (tiny : 16*b ≤ 1)
    (ln : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A) :
    D^2*(∑ i, markRadius w B l α x i ^2) ≤ markCharge B A*b := by
  have dp := zero_lt_one.trans_le dd
  have np : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have an : 0 ≤ A := (mul_nonneg (sq_nonneg _) ln).trans aa
  obtain ⟨u,v⟩ := tensor_limit w dp.le kn ow small
  let r := D^3/(n:ℝ)^2
  let g := w.forms.envelope
  have gn (z) : 0 ≤ g z := (w.forms.bounded z).nonneg
  have h4 : (√(l/n))^4 ≤ r := by
    rw [show 4=2*2 by rfl,pow_mul,sq_sqrt (by positivity),div_pow]
    exact div_le_div_of_nonneg_right
      ((pow_le_pow_left₀ ln ld 2).trans (pow_le_pow_right₀ dd (by decide))) (by positivity)
  have co : D^2*α^2*(l/n)^2 ≤ A*r := by
    unfold r
    rw [div_pow,←mul_div_assoc,←mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have p := mul_le_mul aa ld ln an
    linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg D)]
  have sq (i : Fin n) :
      D^2*markRadius w B l α x i ^ 2 ≤
      2*(A*r*g (x i)*(B^2+1)^2+A*r*g (centered x i)*(B^3+1)^2) := by
    have b₀ := w.forms.bounded (x i)
    have b₁ := w.forms.bounded (centered x i)
    have cost : (√(l/n))^4*g (centered x i) ≤ 1 := by
      apply (mul_le_mul_of_nonneg_right h4 (gn _)).trans
      apply le_trans _ (v.trans tiny)
      exact mul_le_mul_of_nonneg_left (single_le_sum (s:=univ)
        (f:=fun j => g (centered x j)) (fun _ _ => gn _) (mem_univ i)) (by unfold r;positivity)
    have c := b₁.trunc_sq (√(l/n))
    rw [localC,if_pos cost] at c
    have a : D^2*|α*markQuad w l x i|^2 ≤ A*r*g (x i) := by
      rw [sq_abs]
      refine le_trans ?_ (mul_le_mul co b₀.quad (sq_nonneg _) (by unfold r;positivity))
      exact le_of_eq (by unfold markQuad;ring)
    have e : D^2*|α*markCube w l x i|^2 ≤ A*r*g (centered x i) := by
      rw [sq_abs]
      refine le_trans ?_ (mul_le_mul co c (sq_nonneg _) (by unfold r;positivity))
      exact le_of_eq (by unfold markCube;ring)
    have d := sq_nonneg (D*(|α*markQuad w l x i| *(B^2+1)-|α*markCube w l x i| *(B^3+1)))
    unfold markRadius
    linarith only [d,mul_le_mul_of_nonneg_right a (sq_nonneg (B^2+1)),
      mul_le_mul_of_nonneg_right e (sq_nonneg (B^3+1))]
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => sq i)).trans ?_
  simp only [←mul_sum,sum_add_distrib,←sum_mul]
  change r*(∑ i,g (x i)) ≤ b at u
  change r*(∑ i,g (centered x i)) ≤ 16*b at v
  unfold markCharge
  linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ A*(B^2+1)^2 by positivity),
    mul_le_mul_of_nonneg_left v (show 0 ≤ A*(B^3+1)^2 by positivity)]

#print axioms marks
end OrdinaryWildThreeHalves.Calibration.Endpoints
