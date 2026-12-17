import SelfNormalized.Section821Pair
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.Experiments (maximum_le_iff)
variable {r l:ℝ}

def swing (P:ProbabilityMeasure (Vec p)) (H:Table p) (a:ℝ) (x:Rows n p):=
  a*contraction H (gramDiff P x)

def hitBudget (P:ProbabilityMeasure (Vec p)) (H:Table p) (a r:ℝ) :=
    {x:Rows n p|r < rootDim p*|swing P H a x|}

theorem hit_price [NeZero n] [NeZero p] (data:dataClass P M κ U) (mn:0≤M) (gn:0≤G)
    (size:a^2*gramMass H^2≤G*logSize 1 p) (rp:0<r):
    (sample P n).real (hitBudget P H a r) ≤ M*G/r^2*rate n p^2:=by
  have l1:=logSize_ge_one 1 p
  have lp:=zero_lt_one.trans_le l1
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have v:=(gram_diff_charge (n:=n) data H).mul (sq_nonneg (rootDim p*a))
  refine (measureReal_mono ?_).trans ((v.large (sq_pos_of_pos rp)).trans ?_)
  · intro x hx
    change r<rootDim p* |a*contraction H (gramDiff P x)| at hx
    have h:=pow_le_pow_left₀ rp.le hx.le 2
    rw [mul_pow,sq_abs,mul_pow,←mul_assoc,←mul_pow] at h
    exact h
  rw [dim_eq,mul_pow,sq_sqrt lp.le,rate_squared]
  have q:(logSize 1 p)^2≤logSize n p^3:=(pow_le_pow_left₀ lp.le (log_restrict p) 2).trans
    (pow_le_pow_right₀ (logSize_ge_one n p) (by decide))
  unfold gramMass at size
  calc
    _ = M*logSize 1 p*(a^2*(∑i,∑j,|H i j|)^2)/n/r^2:=by ring
    _ ≤ M*logSize 1 p*(G*logSize 1 p)/n/r^2:=by gcongr
    _ = M*G/r^2*((logSize 1 p)^2/n):=by ring
    _ ≤ _:=by gcongr

theorem lower_center (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃r:ℝ,0<r ∧ ∀(p:ℕ)[NeZero p](P:ProbabilityMeasure (Vec p))
      (F:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U → (∀i j,(∑b,F i b*F j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve F s∈Icc η (1-η) → η/4≤gaussianMaxCDF F (s-r/rootDim p):=by
  let W:=|2*localGaussianSlope U (η/2)|+1
  have wp:0<W:=by unfold W;positivity
  let r:=min 1 (η/2/W)
  have rp:0<r:=by unfold r;positivity
  refine ⟨r,rp,?_⟩
  intro p _ P F data fac s tc
  have pn:=root_pos p
  have nn:0≤r/rootDim p:=by positivity
  have e:r/rootDim p*√(logSize 1 p)=r:=by rw [←dim_eq,div_mul_cancel₀ _ pn.ne']
  have z:=Move.absolute_slope (n:=1) P F data fac up ep (by linarith) tc nn
    (e.le.trans (min_le_left ..)) (t:=s-r/rootDim p) (by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg nn])
  rw [e] at z
  have b:=z.trans ((mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) rp.le).trans
    (show W*r≤η/2 from (le_div_iff₀' wp).mp (min_le_right ..)))
  have ct:curve F (s-r/rootDim p)∈Icc (η/2) (1-η/2):=by
    constructor <;> linarith only [tc.1,tc.2,(abs_le.mp b).1,(abs_le.mp b).2]
  exact (show η/4=η/2/2 by ring).le.trans (Move.central_abs F (half_pos ep) ct).1

end OrdinaryWildThreeHalves.EvenFit.Moving
