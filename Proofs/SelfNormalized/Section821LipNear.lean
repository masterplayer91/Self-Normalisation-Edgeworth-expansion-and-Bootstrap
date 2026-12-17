import SelfNormalized.Section821LipPair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {B M κ U s t r L V η:ℝ}
open SelfNormalized.WildCube (curve reference_level curve_mono)
open SelfNormalized.EmpiricalCube (factorRadius)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open WildWinnerShift (likelihood translated_mass)

open SelfNormalized.WildCube (Parameters Data fitted wildCDF signedError)
open SelfNormalized.Experiments (maximum uniformError wildSingle)
open SelfNormalized.Specification (projectedGap)
open Moving (edge dim_eq)
variable {ν:ProbabilityMeasure ℝ} {β u γ a c Q G C K W N d:ℝ}
  {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ} {H T:Table p}
set_option maxHeartbeats 4400000

def shiftsDecision [NeZero p] (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (H:Table p) (b a s:ℝ):Set (Rows n p):=
  {x | let m:=maximum .absolute x
       (m≤fitted ν a x ∧ s<m+b*contraction H (gramDiff P x)) ∨
       (fitted ν a x<m ∧ m+b*contraction H (gramDiff P x)≤s)}

theorem shift_local [NeZero p] (x:Rows n p)
    (std:SelfNormalized.Specification.standardRows P)
    (fac:∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j)
    (ep:0<η) (ha:a∈Icc η (1-η)) (qp:0<Q)
    (dp:0<d) (du:d≤η/2)
    (bad:x∈shiftsDecision ν P H (1/Q) a s)
    (f:∀t:ℝ, |curve A t-a|≤d → |wildCDF ν t x-curve A t| < d)
    (g:∀t:ℝ, |curve A t-a|≤d → |curve A t-a-Q*(t-s)|≤d/2)
    (small:|contraction H (gramDiff P x)|<d/2):
    |curve A (maximum .absolute x)-a|≤d:=by
  let l:=factorRadius A (a-d)
  let r:=factorRadius A (a+d)
  have lo:curve A l=a-d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have hi:curve A r=a+d:=reference_level P A std fac (half_pos ep)
    ⟨by linarith [ha.1],by linarith [ha.2]⟩
  have ll:|curve A l-a|≤d:=by rw [lo];exact abs_le.mpr ⟨by linarith,by linarith⟩
  have rr:|curve A r-a|≤d:=by rw [hi];exact abs_le.mpr ⟨by linarith,by linarith⟩
  have b:=SelfNormalized.WildCube.cutoff_bracket ν x
    (show wildCDF ν l x<a by linarith only [(abs_lt.mp (f l ll)).2,lo])
    (show a≤wildCDF ν r x by linarith only [(abs_lt.mp (f r rr)).1,hi])
  let z:=contraction H (gramDiff P x)
  let m:=maximum .absolute x
  have e:Q*(1/Q*z)=z:=by rw [←mul_assoc,mul_one_div_cancel qp.ne',one_mul]
  change |z|<d/2 at small
  have both:l≤m ∧ m≤r:=by
    rcases bad with ⟨h,h'⟩|⟨h,h'⟩
    · refine ⟨le_of_mul_le_mul_left ?_ qp,h.trans b.2⟩
      change s<m+1/Q*z at h'
      linarith only [e,lo,(abs_le.mp (g l ll)).1,(abs_lt.mp small).2,
        mul_lt_mul_of_pos_left h' qp]
    · refine ⟨b.1.trans h.le,le_of_mul_le_mul_left ?_ qp⟩
      change m+1/Q*z≤s at h'
      linarith only [e,hi,(abs_le.mp (g r rr)).2,(abs_lt.mp small).1,
        mul_le_mul_of_nonneg_left h' qp.le]
  exact abs_le.mpr ⟨by linarith only [curve_mono A both.1,lo],
    by linarith only [curve_mono A both.2,hi]⟩

def shrinkCost (K c:ℝ):=(2/c)*((K+1)/c^2+1)
theorem shrink_pos (kp:0<K) (cp:0<c):0<shrinkCost K c:=by
  unfold shrinkCost;positivity

theorem absorb_shift {b y z E w v:ℝ}
    (cp:0<c) (kp:0<K) (nn:4≤c*N)
    (en:0≤E) (yn:0≤y) (wn:0≤w)
    (large:c*E≤w+(K+1)*y^2+v)
    (err:N*w<E) (near:8*(K+1)*y≤c)
    (tri:y≤E+b) (sq:b^2≤z^2/c^2) (bill:z^2≤v):
    E≤shrinkCost K c*v:=by
  have q:y^2≤2*y*E+b^2:=by
    linarith only [mul_le_mul_of_nonneg_left tri yn,sq_nonneg (y-b)]
  have k0:0≤K+1:=by positivity
  have sq':(K+1)*y^2 ≤ c*E/4+(K+1)*(v/c^2):=by
    have z₂:=sq.trans (div_le_div_of_nonneg_right bill (sq_nonneg _))
    linarith only [mul_le_mul_of_nonneg_left q k0,mul_le_mul_of_nonneg_right near en,
      mul_le_mul_of_nonneg_left z₂ k0]
  have wc:4*w≤c*E:=by
    linarith only [mul_le_mul_of_nonneg_right nn wn,mul_lt_mul_of_pos_left err cp]
  unfold shrinkCost
  rw [mul_assoc,div_mul_eq_mul_div,le_div_iff₀ cp,add_mul,div_mul_eq_mul_div (K+1) _ _,mul_div_assoc (K+1)]
  linarith only [large,wc,sq']

theorem shift_pivot [NeZero n] [NeZero p] (x:Rows n p)
    (ac:(ν:Measure ℝ)≪volume) (ap:0<a) (au:a<1) (qp:0<Q)
    (bad:x∈shiftsDecision ν P H (1/Q) a s) (mp:0<maximum .absolute x):
    Q*|maximum .absolute x+1/Q*contraction H (gramDiff P x)-s| ≤
    |wildCDF ν (maximum .absolute x) x-
      (a+Q*(maximum .absolute x-s)+contraction H (gramDiff P x))|:=by
  let z:=contraction H (gramDiff P x)
  let m:=maximum .absolute x
  have f:=fitted_directions ac ap au x mp
  have e:Q*(1/Q*z)=z:=by rw [←mul_assoc,mul_one_div_cancel qp.ne',one_mul]
  change Q*|m+1/Q*z-s| ≤ |wildCDF ν m x-(a+Q*(m-s)+z)|
  rcases bad with ⟨h,h'⟩|⟨h,h'⟩
  · rw [abs_of_pos (sub_pos.mpr h')]
    exact le_trans (by linarith only [e,f.1 h]) (neg_le_abs _)
  · rw [abs_of_nonpos (sub_nonpos.mpr h')]
    exact le_trans (by linarith only [e,f.2 h]) (le_abs_self _)

end OrdinaryWildThreeHalves.EvenFit
