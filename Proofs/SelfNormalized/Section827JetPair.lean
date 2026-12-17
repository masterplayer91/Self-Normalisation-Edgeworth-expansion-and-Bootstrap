import SelfNormalized.Section825RunSlots
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap momentBound)
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u a b K H M U C L ρ η κ : ℝ}

/-- The two entries are values at opposite numerator frequencies. The
scatter frequency is unchanged. C and Q include the row Gaussian factor. -/
structure JetPair (B u:ℝ) (f g C Q:ℂ) : Prop where
  un : 0≤u
  bn : 1≤B
  left : ‖f‖≤B*u^3
  right : ‖g‖≤B*u^3
  cubic : ‖C‖≤B*u^3
  sum4 : ‖(f+g)/2‖≤B*u^4
  odd5 : ‖(f-g)/2-C‖≤B*u^5
  even6 : ‖(f+g)/2-Q‖≤B*u^6

variable {B v y:ℝ} {f g c q h j d l s₁ s₂ s₃ s₄:ℂ}

theorem JetPair.diff3 (h:JetPair B u f g c q):‖(f-g)/2‖≤B*u^3:=by
  rw [norm_div,Complex.norm_ofNat]
  linarith only [norm_sub_le f g,h.left,h.right]

theorem JetPair.two (a:JetPair B u f g c q) (b:JetPair B v h j d l):
    ‖(f*h+g*j)/2-c*d‖ ≤ 2*B^2*(u^3*v^3)*(u^2+v^2):=by
  have un:=a.un
  have vn:=b.un
  have bn:0≤B:=zero_le_one.trans a.bn
  rw [show (f*h+g*j)/2-c*d=((f+g)/2)*((h+j)/2)+
    ((f-g)/2-c)*((h-j)/2)+c*((h-j)/2-d) by ring]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  simp only [norm_mul]
  refine (add_le_add (add_le_add (mul_le_mul a.sum4 b.sum4 (norm_nonneg _) (by positivity))
    (mul_le_mul a.odd5 b.diff3 (norm_nonneg _) (by positivity)))
    (mul_le_mul a.cubic b.odd5 (norm_nonneg _) (by positivity))).trans ?_
  nlinarith only [mul_nonneg (show 0≤B^2*(u^3*v^3) by positivity)
    (show 0≤u^2+v^2-u*v by nlinarith only [sq_nonneg (u-v),mul_nonneg un vn])]

theorem JetPair.three (a:JetPair B u f g c q) (b:JetPair B v h j d l)
    (e:JetPair B y s₁ s₂ s₃ s₄):
    ‖(f*h*s₁+g*j*s₂)/2‖ ≤ B^3*(u^3*v^3*y^3)*(u+v+y):=by
  have un:=a.un
  have vn:=b.un
  have yn:=e.un
  have bn:0≤B:=zero_le_one.trans a.bn
  rw [show (f*h*s₁+g*j*s₂)/2=((f+g)/2)*h*s₁-
    g*((h+j)/2)*s₁+g*j*((s₁+s₂)/2) by ring]
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  simp only [norm_mul]
  refine (add_le_add (add_le_add (mul_le_mul
    (mul_le_mul a.sum4 b.left (norm_nonneg _) (by positivity)) e.left (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul a.right b.sum4 (norm_nonneg _) (by positivity)) e.left
      (norm_nonneg _) (by positivity)))
    (mul_le_mul (mul_le_mul a.right b.right (norm_nonneg _) (by positivity)) e.sum4
      (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

#print axioms JetPair.three

end SelfNormalized.TwoRunBounds
end
