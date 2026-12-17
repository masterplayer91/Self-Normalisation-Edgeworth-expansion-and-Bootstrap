import SelfNormalized.Section837Second
import SelfNormalized.Section837Third
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {v : Fin n → ℝ} {s β : ℝ}

def translationCost (B : ℝ) :=
  (1+B^2)*(centerCoef B*7) + centerCoef (B^2+1)*7 +
    (centerCoef B*7+32*fourthFactor B)

theorem translated [NeZero n] (dd : 1 ≤ D)
    (good : x ∉ originalBad M D) (ok : v ∉ fitBad x D B)
    (ok' : squaresNoise v ∉ meanBad D (B^2+1) x)
    (kn : 0 ≤ K) (ow : ∀ j,tensorWeight w j ≤ ω j)
    (paid : bill (D^3/n) K (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (lo : 0 ≤ l) (ld : l ≤ D) :
    |quadraticError w l x v + cubicError w l x v| ≤ translationCost B*b := by
  classical
  have dn := zero_le_one.trans dd
  have bv : ∀ i,|v i| ≤ B := by by_contra h;exact ok (Or.inl h)
  have fit : admissibleFit x (draw x v) D B :=
    Or.inr ⟨v,bv,fun u => ok (Or.inr (Or.inl u)),fun u => ok (Or.inr (Or.inr u)),rfl⟩
  have a := risk_total w dd kn ow paid rb
  have m₀ := square_cost w (by unfold centerCoef;positivity : 0 ≤ centerCoef B)
    a (mean_budget dd good (y:=x) (B:=B) (Or.inl rfl)) ld
  have m₁ := square_cost w (by unfold centerCoef;positivity : 0 ≤ centerCoef B)
    a (mean_budget dd good fit) ld
  have m₂ := square_cost w (by unfold centerCoef;positivity : 0 ≤ centerCoef (B^2+1))
    a (multiplier_mean (x:=x) dd ok') ld
  have eq := (quadratic_translation w x bv lo).trans
    (add_le_add (mul_le_mul_of_nonneg_left m₀ (by positivity)) m₂)
  have cp := (tensor_limit w dn kn ow paid).1
  have ck : l^2 ≤ D^3 := (pow_le_pow_left₀ lo ld 2).trans (pow_le_pow_right₀ dd (by decide))
  have ce : (l^2/(n:ℝ)^2)*(∑ i,w.forms.envelope (draw x v i)) ≤ fourthFactor B * b := by
    have nn : 0 ≤ ∑ i,w.forms.envelope (draw x v i) := by
      unfold Forms.envelope
      exact sum_nonneg fun i _ => sum_nonneg fun j _ => by positivity
    apply le_trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right ck (sq_nonneg _)) nn)
    apply le_trans (mul_le_mul_of_nonneg_left (env_raw w fit) (by positivity))
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left cp (by unfold fourthFactor; positivity)
  have ec := cubic_translation w x v lo
  apply (abs_add_le ..).trans
  unfold translationCost
  dsimp only at ec
  linarith only [eq,ec,ce,m₁]
#print axioms translated
end OrdinaryWildThreeHalves.Calibration.Endpoints
