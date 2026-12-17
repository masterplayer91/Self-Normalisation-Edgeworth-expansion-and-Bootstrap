import SelfNormalized.Section840SignedSlots
import SelfNormalized.Section840SignedTarget
import SelfNormalized.Section840CoreCenter
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


def signedJet (n:ℕ) (a:Fin k→ℂ) (J:Fin k→Fin p) (s:ℝ) (h:Vec p→ℝ) (x:Vec p) :=
  One.skew (Z n a J x) (shift n a s (logSize n p) J h x)

def symbol (n:ℕ) (P:ProbabilityMeasure (Vec p)) (a:Fin k→ℂ) (J:Fin k→Fin p) (s:ℝ)
    (h:Vec p→ℝ) := ∫x,signedJet n a J s h x ∂(P:Measure (Vec p))

/-- The covariance of the numerator with the shift is part of the cubic term. -/
theorem symbol_split (a:Fin k→ℂ) (J:Fin k→Fin p) (s:ℝ) (h:Vec p→ℝ) (x:Vec p) :
    signedJet n a J s h x =
      One.skew (Z n a J x) (Dq n a s J x) +
        Z n a J x * common n a s (logSize n p) h x:=by
  unfold signedJet One.skew shift
  ring

theorem jet_coefficients [NeZero n] (a:Fin k→ℂ) (J:Fin k→Fin p) (s:ℝ)
    (h:Vec p→ℝ) (x:Vec p) :
    signedJet n a J s h x =
    (∑i,∑j,∑l,(thirdSlot n J i j l x:ℂ)*(a i*a j*a l))+
      ∑i,∑j,(secondSlot n J s h i j x:ℂ)*(a i*a j):=by
  rw [symbol_split]
  let z:=Z n a J x
  have e:z^3/6=∑i,∑j,∑l,(thirdSlot n J i j l x:ℂ)*(a i*a j*a l):=by
    unfold z Z linearWave
    rw [pow_succ,pow_two,mul_sum,sum_div]
    apply sum_congr rfl;intro i _
    rw [mul_sum,sum_mul,sum_div]
    apply sum_congr rfl;intro j _
    rw [sum_mul,sum_mul,sum_div]
    apply sum_congr rfl;intro l _
    unfold rawBlockRow thirdSlot;push_cast;ring
  unfold One.skew
  rw [show Z n a J x ^3/6 = _ from e]
  rw [show ∀A B C:ℂ,A-B+C=A+(C-B) by intros;ring]
  congr 1
  rw [←mul_sub]
  unfold Z linearWave common Dq quadraticWave
  rw [div_mul_eq_mul_div,sum_mul]
  apply sum_congr rfl;intro i _
  rw [sum_mul,sum_div,←sum_sub_distrib,mul_sum]
  apply sum_congr rfl;intro j _
  unfold rawBlockRow secondSlot;push_cast;ring
#print axioms jet_coefficients
open Section811
theorem sum_symbol [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (a:Fin k→ℂ) (J:Fin k→Fin p) (s:ℝ):
    symbol n P a J s h =
    (∑i,∑j,∑l,(cumulant3 n P J i j l:ℂ)*(a i*a j*a l))+
      ∑i,∑j,(cumulant2 n P J s h i j:ℂ)*(a i*a j):=by
  obtain ⟨th,se⟩:=slot_integrable data sc n J s
  let f:=fun i j l x=>(thirdSlot n J i j l x:ℂ)*(a i*a j*a l)
  let g:=fun i j x=>(secondSlot n J s h i j x:ℂ)*(a i*a j)
  have i3(i j l):Integrable (f i j l) (P:Measure (Vec p)):=((th i j l).ofReal (𝕜:=ℂ)).mul_const _
  have i2(i j):Integrable (g i j) (P:Measure (Vec p)):=((se i j).ofReal (𝕜:=ℂ)).mul_const _
  have i3'(i j):Integrable (fun x=>∑l,f i j l x) (P:Measure (Vec p)):=
    integrable_finset_sum _ fun l _=>i3 i j l
  have i3''(i):Integrable (fun x=>∑j,∑l,f i j l x) (P:Measure (Vec p)):=
    integrable_finset_sum _ fun j _=>i3' i j
  have i2'(i):Integrable (fun x=>∑j,g i j x) (P:Measure (Vec p)):=
    integrable_finset_sum _ fun j _=>i2 i j
  have a3:=integrable_finset_sum univ (fun i _=>i3'' i)
  have a2:=integrable_finset_sum univ (fun i _=>i2' i)
  unfold symbol
  simp_rw [jet_coefficients]
  erw [integral_add a3 a2,integral_finset_sum _ (fun i _=>i3'' i),
    integral_finset_sum _ (fun i _=>i2' i)]
  congr 1
  · apply sum_congr rfl;intro i _
    rw [integral_finset_sum _ (fun j _=>i3' i j)]
    apply sum_congr rfl;intro j _
    rw [integral_finset_sum _ (fun l _=>i3 i j l)]
    apply sum_congr rfl;intro l _
    unfold f cumulant3; rw [integral_mul_const,integral_complex_ofReal]
  · apply sum_congr rfl;intro i _
    rw [integral_finset_sum _ (fun j _=>i2 i j)]
    apply sum_congr rfl;intro j _
    unfold g cumulant2; rw [integral_mul_const,integral_complex_ofReal]

theorem score_rep [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (D:Fin k→Vec p) (J:Fin k→Fin p) (s:ℝ):
    FitRep (scoreDensity n P J D s h) (fun z=>1+n*symbol n P (fun i=>fitEval (D i) z) J s h):=by
  have c:=FitRep.sum (fun i=>FitRep.sum (fun j=>FitRep.sum (fun l=>
    (One.fit_cubic (D i) (D j) (D l)).smul (cumulant3 n P J i j l))))
  have b:=FitRep.sum (fun i=>FitRep.sum (fun j=>
    (fit_quadratic (D i) (D j)).smul (cumulant2 n P J s h i j)))
  apply ((fit_unit p).add ((c.add b).smul (n:ℝ))).congr
  intro z
  rw [sum_symbol data sc,Complex.ofReal_natCast]

theorem score_transform [NeZero n] (data:dataClass P M κ U) (sc:Score P h L)
    (J:Fin k→Fin p) (D A:Fin k→Vec p) (fac:∀i j,(∑l,A i l*A j l)=pop J P i j)
    (dual:∀i j,(∑l,D i l*A j l)=if i=j then 1 else 0) (s:ℝ) (a:Fin k→ℂ) :
    (∫w,(scoreDensity n P J D s h w:ℂ)*Complex.exp (∑j,a j*(fitFactor A w j:ℂ)) ∂fitStd p)=
        Complex.exp (quad a 0 (pop J P))*(1+n*symbol n P a J s h):=by
  simp_rw [fit_phase_eq]
  rw [(score_rep data sc _ _ _).transform,fit_pull_core A _ fac]
  simp_rw [fit_pull_eval D A dual]
  simp [quad,mul_comm]
#print axioms score_transform
end OrdinaryWildThreeHalves.EvenFit.Signed
