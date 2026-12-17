import SelfNormalized.Section839TailRates
import SelfNormalized.Section839IntActual
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

open Base
open OrdinaryWildThreeHalves.EvenFit.Moving (weight)
variable {ι : Type*} [Fintype ι] {τ ρ u Λ f charge L₀ Q X T V β B₀ : ℝ}
variable {ω:Fin p→ℝ}
set_option maxHeartbeats 4400000

theorem low_total {W E T₀:ℝ} (mn:0≤M) (rn:0≤R) (t0:T₀ ≤ T)
    (sa: W ≤ axisCost M K η L₀*X*linearCost L₀ (markCost (M+1) (L₀*1) (L₀^2)) T*R)
    (s0:E≤W+T₀*R) : E≤fullCost M K η L₀ X T*R:=by
  apply s0.trans
  unfold fullCost
  rw [add_mul _ T,add_mul _ (_*linearCost ..)]
  have q:=zero_le_one.trans (tailBudget_ge_one M K η)
  exact add_le_add (sa.trans (le_add_of_nonneg_left (by positivity)))
    (mul_le_mul_of_nonneg_right t0 rn)

theorem high_total [NeZero n] [NeZero p] {W E T₀:ℝ}
    (h:Response.Central P F M κ K η (Response.height η p) s)
    (mn:0≤M) (small:logSize n p^3/n≤1) (t0:T₀ ≤ T)
    (sa: W ≤ axisCost M K η L₀*X*linearCost L₀ (markCost (M+1) (L₀*1) (L₀^2)) T*(logSize n p^3/n))
    (s0:E≤ ((1+4*(1+M)*L₀^4)*(logSize n p^3/n) +
        M/(1*√n/√(logSize n p))^4 * tailSum P n s + W) + T₀*(logSize n p^3/n)) :
    E≤fullCost M K η L₀ X T*(logSize n p^3/n):=by
  have dp:=zero_le_one.trans (logSize_ge_one n p)
  have rn:0≤logSize n p^3/n:=by positivity
  apply s0.trans
  unfold fullCost
  rw [tail_rate (M:=M) (n:=n) P zero_lt_one s,add_mul _ T,add_mul _ (_*linearCost ..),
    add_mul (1+4*(1+M)*L₀^4)]
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) sa) (mul_le_mul_of_nonneg_right t0 rn)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tailSum_bound h mn small)
    (by positivity)) rn

theorem profile_pair {w : Weights ι p} [NeZero p] [NeZero n]
    (law:dataClass P M κ K) (mn:0≤M) (bn:0≤B₀)
    (gn:0≤g) (gb:g≤B₀*√D) (dd:logSize n p≤D) (dl:D≤Λ*logSize n p)
    (ss:|s|≤L₀*√(logSize n p)) (gap:projectedGap P 1 u ρ)
    (up:0<u) (r0:0≤ρ) (r1:ρ<1) (bal₁:n≤3*k) (bal₂:n≤3*m) (ct:|τ|≤B^4) (j:Fin p) (d:ℝ) :
    let Y := scaled n g (rowScore P w τ d)
    let R := fun l (μ : Measure (Rows l p)) => profile μ
      (adjusted n (s/(2*√n)) j Y) (logSize n p^2/n)
    let X:=2*profileBudget M B₀ Λ L₀ 1 u ρ B
    let S:=R m (Base.sample P m)+R k (Base.sample P k)
    let J:=R m (tilt n m P s 1 j)+R k (tilt n k P s 1 j)
    (0≤S ∧ S≤X) ∧ (0≤J ∧ J≤X):=by
  have l:=actual_profiles w law mn bn zero_le_one gn gb dd dl ss gap up r0 r1 bal₂ j τ d (s/(2*√n))
  have r:=actual_profiles w law mn bn zero_le_one gn gb dd dl ss gap up r0 r1 bal₁ j τ d (s/(2*√n))
  have q:=profileCost_class (L₀:=L₀) (Λ:=Λ) (r:=1) (B:=B₀) (u:=u) mn r1 ct
  intro Y R X S J
  unfold X
  rw [two_mul]
  exact ⟨⟨add_nonneg l.1.1 r.1.1,add_le_add (l.1.2.trans q) (r.1.2.trans q)⟩,
         ⟨add_nonneg l.2.1 r.2.1,add_le_add (l.2.2.trans q) (r.2.2.trans q)⟩⟩

end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
