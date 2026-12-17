import SelfNormalized.Section838Discount
import SelfNormalized.Section838StripNorm
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

def deletionCut (p:ℕ) (s:ℝ):=√((s-margin p s)^2-1)
theorem deletion_sq (hs:3≤s) (p:ℕ): (deletionCut p s)^2=(s-margin p s)^2-1 := by
  have qp : 1 ≤ densityScale p := le_add_of_nonneg_right (sqrt_nonneg _)
  have a := (div_le_one (zero_lt_one.trans_le qp)).mpr qp
  have b : √(2*(1/densityScale p)/(1+|s|)) ≤ 1 := by
    refine sqrt_le_iff.mpr ⟨by norm_num,?_⟩
    apply (div_le_iff₀ (by positivity : 0 < 1+|s|)).mpr
    linarith only [le_abs_self s,hs,a]
  have z : 1 ≤ s-margin p s:=by unfold margin;linarith only [hs,a,b]
  exact sq_sqrt (by nlinarith only [z])

/-- The scalar level lost by a deletion costs a bounded amount in the
Gaussian exponent throughout the central level interval. -/
theorem deletion_exp (hs:3≤s) (kn:0≤K) (sc:s≤K*densityScale p) :
    (1-(deletionCut p s)^2)/2 ≤ 2+2*K + -(s^2)/2 := by
  rw [deletion_sq hs]
  have h:=margin_bound (by linarith : 0 ≤ s) kn sc
  linarith only [h,sq_nonneg (margin p s)]

theorem deletion_upper (hs:3≤s) (p:ℕ):deletionCut p s≤s:=by
  have mn:0≤margin p s:=by unfold margin densityScale; positivity
  have up:margin p s≤s:=margin_small hs
  apply le_of_sq_le_sq _ (by linarith)
  rw [deletion_sq hs]
  linarith only [mul_nonneg mn (sub_nonneg.mpr up),sq_nonneg (margin p s)]

theorem central_location [NeZero n] [NeZero p]
    (h:Response.Central P F M κ U η (Response.height η p) s) (hs:3≤s):
    s≤Response.factor η*densityScale p ∧
    deletionCut p s+1 ≤ (1+Response.factor η)*√(logSize n p):=by
  have f:=zero_le_one.trans (Response.fac_one η)
  have a:s≤Response.factor η*√(logSize 1 p):=(le_abs_self s).trans h.sq
  have b:1≤√(logSize n p):=by simpa using sqrt_le_sqrt (logSize_ge_one n p)
  refine ⟨a.trans (mul_le_mul_of_nonneg_left (Response.dim_lower _) f),?_⟩
  rw [add_mul,one_mul,add_comm (deletionCut p s)]
  exact add_le_add b (((deletion_upper hs _).trans a).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Response.log_mono n p)) f))

/-- Retain the factor D to avoid assuming an inverse Mills ratio. -/
theorem central_absorb [NeZero n] [NeZero p]
    (h:Response.Central P F M κ U η (Response.height η p) s) (hs:3≤s):
    (deletionCut p s+1)*((p:ℝ)*exp (-(s^2)/2)) ≤
    (3*(1+Response.factor η)*Response.densityCost U η)*logSize n p:=by
  have a:0≤deletionCut p s+1:=by unfold deletionCut; positivity
  have d:=densityScale_bound (n:=n) (p:=p) (le_refl _)
  have f:=zero_le_one.trans (Response.fac_one η)
  have q:=normalTailConstant_pos
  have c:0≤Response.densityCost U η:=by unfold Response.densityCost; positivity
  have b:=h.discount.trans (mul_le_mul_of_nonneg_left d c)
  refine (mul_le_mul (central_location (n:=n) h hs).2 b (by positivity) (by positivity)).trans_eq ?_
  rw [show ∀u v x:ℝ,u*x*(v*(3*x))=3*u*v*x^2 from fun _ _ _=>by ring,
    sq_sqrt (zero_le_one.trans (logSize_ge_one n p))]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
