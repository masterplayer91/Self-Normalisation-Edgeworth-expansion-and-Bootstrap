import FixedRow
import RawContour

noncomputable section
namespace SelfNormalized.FixedDimension
open MeasureTheory ProbabilityTheory Real Filter Finset
open Specification Experiments RowCoefficient CutProjection ProjectionDisk ShiftedInversion
open scoped BigOperators Topology

/-- A uniformly bounded real tilt for the adaptive common cutoff. -/
theorem adaptive_tilt_budget (p:ℕ) {q M ρ₀ ρ:ℝ} (q2:2≤q) (m0:0≤M) (sep:ρ₀<ρ) :
    ∀ᶠ τ:ℝ in atTop,∀(J:Finset (Fin p)) (a t:Vec p) {r H:ℝ},0<r → 1≤H → r*H*τ=1 →
    (∀j∈J,|a j|≤1)→(∀j∈J,|t j|≤H)→
    ρ₀+2*exp (2*exponentBound J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2))*
      firstMomentBound J M (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2)+2*((J.card:ℝ)*(M/τ^q))≤ρ := by
  let K:ℝ:=(p:ℝ)+1
  have K0:0<K:=by dsimp [K];positivity
  let B:=2*exp (4*K)*K*(3+2*M)+2*K*M
  have b0:0≤B:=by dsimp [B];positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (B/(ρ-ρ₀))] with τ τ1 big
  intro J a t r H r0 h1 scale ab tb
  have tp:0<τ:=by linarith
  have rg:r*τ≤1:=by
    calc r*τ≤r*H*τ:=mul_le_mul_of_nonneg_right (le_mul_of_one_le_right r0.le h1) tp.le
         _=1:=scale
  have KJ:(J.card:ℝ)≤K:=by
    have h:J.card≤p:=by simpa using J.card_le_univ
    dsimp [K];exact_mod_cast h.trans (Nat.le_succ _)
  have ac (j) (hj:j∈J): |r*a j| *τ≤1:=by
    rw [abs_mul,abs_of_pos r0]
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right r0.le (ab j hj)) tp.le).trans rg
  have qc (j) (hj:j∈J): |-(r^2)*a j*t j/2| *(τ^2+1)≤1:=by
    rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg r),abs_of_pos (by norm_num : (0:ℝ)<2)]
    have p1: r^2*|a j| *|t j|≤r^2*H:=(mul_le_mul (mul_le_of_le_one_right (sq_nonneg _) (ab j hj)) (tb j hj) (abs_nonneg _) (sq_nonneg _))
    have τsq : 1≤τ^2:=one_le_pow₀ τ1
    have mr:r^2*H*τ^2≤1:=by calc
      _=(r*H*τ)*(r*τ):=by ring
      _≤1:=by rw [scale,one_mul];exact rg
    have z0:0≤r^2*H:=by positivity
    nlinarith only [mul_le_mul_of_nonneg_right p1 (by positivity : 0≤τ^2+1),
      mul_le_mul_of_nonneg_left τsq z0,mr]
  have eb:exponentBound J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2)≤2*K:=by
    unfold exponentBound
    exact (Finset.sum_le_sum (g:=fun _=>(2:ℝ)) (fun j m=>by simpa only [one_add_one_eq_two] using add_le_add (ac j m) (qc j m))).trans (by simp;linarith)
  have qτ:τ≤τ^2+1:=by nlinarith [sq_nonneg (τ-1)]
  have tlt: firstMomentBound J M (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2)*τ≤K*(3+2*M):=by
    unfold firstMomentBound;rw [Finset.sum_mul]
    calc
      _≤∑ _∈J, (3+2*M):=by
        apply Finset.sum_le_sum;intro j m
        have w:|-(r^2)*a j*t j/2| *τ≤1:=(mul_le_mul_of_nonneg_left qτ (abs_nonneg _)).trans (qc j m)
        nlinarith only [mul_le_mul_of_nonneg_right (ac j m) (by positivity : 0≤1+M),
          mul_le_mul_of_nonneg_right w (by positivity : 0≤2+M)]
      _≤_:=by rw [Finset.sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right KJ (by positivity)
  have f0:0≤firstMomentBound J M (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2):=by
    unfold firstMomentBound;exact sum_nonneg (fun j _=>by positivity)
  have den : τ≤τ^q:=by simpa only [rpow_one] using rpow_le_rpow_of_exponent_le τ1 (by linarith : 1≤q)
  have d: (M/τ^q)*τ≤M:=by
    rw [div_mul_eq_mul_div];exact (div_le_iff₀ (rpow_pos_of_pos tp _)).mpr (mul_le_mul_of_nonneg_left den m0)
  have b1 : (J.card:ℝ)*(M/τ^q)*τ≤K*M :=by
    rw [mul_assoc];exact mul_le_mul KJ d (by positivity) (le_of_lt K0)
  have ei : exp (2*exponentBound J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2))≤exp (4*K):=exp_le_exp.mpr (by linarith)
  have fin:= (div_le_iff₀ (sub_pos.mpr sep)).mp big
  have mult:=mul_le_mul ei tlt (mul_nonneg f0 tp.le) (exp_pos _).le
  apply (mul_le_mul_iff_of_pos_right tp).mp
  dsimp only [B] at fin
  let E:=exp (2*exponentBound J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2))
  let F:=firstMomentBound J M (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2)
  let T:=(J.card:ℝ)*(M/τ^q)
  change (ρ₀+2*E*F+2*T)*τ≤ρ*τ
  calc _=ρ₀*τ+2*(E*(F*τ))+2*(T*τ):=by ring
       _≤ρ₀*τ+2*(exp (4*K)*(K*(3+2*M)))+2*(K*M):=
         add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left mult (by norm_num : (0:ℝ)≤2)) _) (mul_le_mul_of_nonneg_left b1 (by norm_num : (0:ℝ)≤2))
       _≤ρ*τ:=by linarith only [fin]

def tiltedRow {p} (P:RowLaw p) (J:Finset (Fin p)) (τ r:ℝ) (t a:Vec p) := ∫y,
   exp (cutPhase J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2) y) ∂(P:Measure (Vec p))

/-- The Fourier transform of the actual fixed-dimensional tangent powers satisfies the full
Gaussian-to-Cramér plateau, with no polynomial penalty at high frequencies. -/
theorem adaptive_damping {p} {q M b ρ₀ ρ:ℝ} (q2:2≤q)(m0:0≤M)(bc:0<b)(r0:0≤ρ₀)(sep:ρ₀<ρ)(r1:ρ<1):
    ∀ᶠ τ:ℝ in atTop,∀(n:ℕ)(P:RowLaw p)(J:Finset (Fin p)) (a t ξ:Vec p) {r H:ℝ},
    J.Nonempty→momentBound P q M→projectedGap P p b ρ₀→0<r→1≤H→ r*H*τ=1→(∀j∈J,|a j|≤1)→(∀j∈J,|t j|≤H)→
    ‖(∫y,Complex.exp (tangent J τ r t (fun j=>(a j:ℂ)+(ξ j:ℂ)*Complex.I) y) ∂(P:Measure (Vec p)))^n‖ ≤
      (tiltedRow P J τ r t a)^n*exp (-(n:ℝ)*((1-ρ^2)/8)*min 1 ((r^2*(∑j∈J,(ξ j)^2))/b^2)) := by
  filter_upwards [adaptive_tilt_budget p q2 m0 sep,eventually_ge_atTop (1:ℝ)] with τ bud τ1
  intro n P J a t ξ r H ne mom gap rp H1 sc aa tt
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let f:=cutPhase J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2)
  let g:=cutPhase J τ (fun j=>r*ξ j) (fun j=> -(r^2)*ξ j*t j/2)
  let μ:Measure (Vec p):=P
  let ν:=Measure.pi (fun _:Fin n=>μ)
  let z:=fun j=>(a j:ℂ)+(ξ j:ℂ)*Complex.I
  let Z:=tiltedRow P J τ r t a
  have fM:Measurable f:=cutPhase_measurable ..
  have d0:0≤exponentBound J τ (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2):=by
    unfold exponentBound;apply sum_nonneg;intro j _;positivity
  have eq(y):tangent J τ r t z y=(f y:ℂ)+(g y:ℂ)*Complex.I := by
    dsimp only [z,tangent,f,g,cutPhase];push_cast;rw [Finset.sum_mul,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro j _;ring
  let oscill:=fun x:Rows n p=> Complex.exp (((∑i,g (x i):ℝ):ℂ)*Complex.I)
  have factor:= undo_iid_exponential_tilt μ f fM d0 (cutPhase_bounded J (by linarith) _ _) n oscill
  letI mSpace (_:Fin n):MeasureSpace (Vec p):=⟨μ⟩
  letI : ∀i:Fin n,SigmaFinite (@volume _ (mSpace i)):=fun _=>inferInstanceAs (SigmaFinite μ)
  let row:=fun y:Vec p=>Complex.exp (tangent J τ r t z y)
  have prod:= @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>Vec p) (fun _=>row) mSpace _
  change (∫x,∏i,row (x i) ∂ν)=∏ _ : Fin n,∫y,row y ∂μ at prod
  have iden(x:Rows n p): (∏i,row (x i))=(exp (∑i,f (x i)):ℂ)*oscill x :=by
    simp only [row,eq,←Complex.exp_sum,oscill,Complex.ofReal_exp,←Complex.exp_add,Complex.ofReal_sum,Finset.sum_mul,Finset.sum_add_distrib]
  rw [Finset.prod_const,card_univ,Fintype.card_fin] at prod
  change ‖(∫ y,row y ∂μ)^n‖≤Z^n*_
  rw [←prod];simp_rw [iden];rw [factor,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _=>(exp_pos _).le))]
  have zn:0≤Z:=integral_nonneg (fun _=>(exp_pos _).le)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg zn _)
  let N:=∑j∈J,(ξ j)^2
  have N0:0≤N:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  by_cases zero:N=0
  · simp only [show (∑j∈J,(ξ j)^2)=0 from zero,mul_zero,zero_div,min_eq_right zero_le_one,exp_zero]
    let W:=likelihood μ f
    let θ:=μ.withDensity (fun x=>ENNReal.ofReal (W x))
    letI:IsProbabilityMeasure θ:=(normalized_tilt μ f fM _ d0 (cutPhase_bounded J (by linarith) _ _)).2.2.2.1
    haveI:IsProbabilityMeasure (Measure.pi fun _:Fin n=>θ):=Measure.pi.instIsProbabilityMeasure _
    exact (norm_integral_le_of_norm_le (integrable_const (μ:=Measure.pi fun _:Fin n=>θ) (1:ℝ))
      (ae_of_all _ (fun x=>by simp [oscill,Complex.norm_exp]))).trans_eq (by simp)
  · have xp:0<r*sqrt N:=mul_pos rp (sqrt_pos.mpr (lt_of_le_of_ne N0 (Ne.symm zero)))
    have fr:(r*sqrt N)^2≤∑j∈J,((r*ξ j)^2+ (-(r^2)*ξ j*t j/2)^2):=by
      rw [mul_pow,sq_sqrt N0,Finset.sum_add_distrib]
      simp_rw [mul_pow];rw [←Finset.mul_sum]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _=>sq_nonneg _)
    have damp:=truncated_tilted_projection (n:=n) P J ne (by simpa using J.card_le_univ) mom q2 (by linarith) bc r0 r1 gap
      (fun j=>r*a j) (fun j=> -(r^2)*a j*t j/2) (fun j=>r*ξ j) (fun j=> -(r^2)*ξ j*t j/2) (r*sqrt N) xp fr
      (bud J a t rp H1 sc aa tt)
    simpa only [mul_pow,sq_sqrt N0] using damp

end SelfNormalized.FixedDimension
