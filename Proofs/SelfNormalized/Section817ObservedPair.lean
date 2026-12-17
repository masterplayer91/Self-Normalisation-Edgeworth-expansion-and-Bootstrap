import SelfNormalized.Section817MotionScale
import SelfNormalized.Section811Orthant
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Motion
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {p k n:ℕ}

def signedRows (P:ProbabilityMeasure (Vec p)) (n:ℕ) (r:ℝ) :=
    (sample P n).map (fun x=>(r,x))
def bothRows (P:ProbabilityMeasure (Vec p)) (n:ℕ) :=
    signedRows P n 1 + signedRows P n (-1)

instance sign_finite (P:ProbabilityMeasure (Vec p)) (n:ℕ) (r:ℝ) :
    IsFiniteMeasure (signedRows P n r):=by unfold signedRows;infer_instance
instance both_finite (P:ProbabilityMeasure (Vec p)) (n:ℕ) :
    IsFiniteMeasure (bothRows P n):=by unfold bothRows;infer_instance

def trial (J:Fin k→Fin p) (s:ℝ) (R:Rows n p→ℝ) (z:ℝ × Rows n p) : Vec k :=fun j=>
  R z.2 + (z.1*(∑i,z.2 i (J j))/√n -s/2*(coordinateEmpiricalSquare (J j) z.2 - 1))

theorem trial_meas (J:Fin k→Fin p) (s:ℝ) {R:Rows n p→ℝ} (hm:Measurable R):
    Measurable (trial J s R):=by unfold trial coordinateEmpiricalSquare;fun_prop

theorem trial_plus [NeZero n] (J:Fin k→Fin p) (s:ℝ) (R:Rows n p→ℝ) (b:Fin k→ℂ)
    (x:Rows n p):
    Complex.exp (∑j,b j*(trial J s R (1,x) j:ℂ)) =
      Complex.exp ((∑j,b j)*(R x:ℂ))*rawWave b s J x := by
  have eq(j):trial J s R (1,x) j=R x+tangentColumn s (J j) x:=by simp [trial,tangentColumn]
  simp only [eq,Complex.ofReal_add,mul_add,sum_add_distrib,←sum_mul,tangent_identity,
    Complex.exp_add]

theorem trial_minus [NeZero n] (J:Fin k→Fin p) (s:ℝ) (R:Rows n p→ℝ) (b:Fin k→ℂ)
    (x:Rows n p):
    Complex.exp (∑j,b j*(trial J s R (-1,x) j:ℂ)) =
      Complex.exp ((∑j,b j)*(R x:ℂ))*Complex.exp (correction b s)*tensor (NegF n b s J) x := by
  have eq(j):trial J s R (-1,x) j=R x+tangentColumn s (J j) (-x):=by
    simp [trial,tangentColumn,coordinateEmpiricalSquare,sum_neg_distrib]
  simp only [eq,Complex.ofReal_add,mul_add,sum_add_distrib,←sum_mul,
    Complex.exp_add,←tangent_identity]
  rw [rawWave,←mul_assoc]
  congr 1
  apply prod_congr rfl;intro i _
  simp [F,NegF,plus,minus,Z,Dq,linearWave,quadraticWave,rawBlockRow,neg_div,sum_neg_distrib]

theorem mixture_eq [NeZero n] (P:ProbabilityMeasure (Vec p))
    (J:Fin k→Fin p) (s:ℝ) {R:Rows n p→ℝ} (hm:Measurable R)
    {b:Fin k→ℂ} (ib:∀j,(b j).re=0):
    (∫z,((1/2:ℝ):ℂ)*Complex.exp (∑j,b j*(trial J s R z j:ℂ)) ∂bothRows P n)=
      ∫x,Complex.exp ((∑j,b j)*(R x:ℂ))*observedCF b s J x ∂sample P n := by
  let f:=fun z=>((1/2:ℝ):ℂ)*Complex.exp (∑j,b j*(trial J s R z j:ℂ))
  have m:=trial_meas J s hm
  have fm:Measurable f:=by unfold f;fun_prop
  have fi(r:ℝ):Integrable f (signedRows P n r):=by
    refine (integrable_const (1/2:ℝ)).mono' fm.aestronglyMeasurable ?_
    filter_upwards with z
    simp [f,norm_mul,Complex.norm_exp,Complex.re_sum,Complex.mul_re,ib]
  have mi(r:ℝ):Measurable (fun x:Rows n p=>(r,x)):=by fun_prop
  have i(r:ℝ):Integrable (fun x=>f (r,x)) (sample P n):=
    (integrable_map_measure fm.aestronglyMeasurable (mi r).aemeasurable).mp (fi r)
  change (∫z,f z ∂(signedRows P n 1 + signedRows P n (-1)))=_
  rw [integral_add_measure (fi _) (fi _),signedRows,signedRows,
    integral_map (mi _).aemeasurable fm.aestronglyMeasurable,
    integral_map (mi _).aemeasurable fm.aestronglyMeasurable,←integral_add (i 1) (i (-1))]
  apply integral_congr_ae;filter_upwards with x
  simp only [f,trial_plus,trial_minus,rawWave,observedCF,observed,even]
  push_cast;ring

def motion (h:Vec p→ℝ) (x:Rows n p):=√(logSize n p)*offset h x

theorem motion_meas (n:ℕ) {h:Vec p→ℝ} (hm:Measurable h):
    Measurable (motion h (n:=n)):=by unfold motion offset;fun_prop


open Section811
open scoped FourierTransform RealInnerProductSpace

theorem pair_diff [NeZero n] (P:ProbabilityMeasure (Vec p))
    (J:Fin k→Fin p) (s:ℝ) {h:Vec p→ℝ} (hm:Measurable h)
    (t:Vec k) :
    (∫z,((1/2:ℝ):ℂ)*Complex.exp (∑j,imagVec t j*
       (trial J s (motion h) z j:ℂ)) ∂bothRows P n) -
    (∫z,((1/2:ℝ):ℂ)*Complex.exp (∑j,imagVec t j*
       (trial J s (fun _=>0) z j:ℂ)) ∂bothRows P n) =
      change n P h (imagVec t) s J (imag (coef n p t)) := by
  have ib:∀j,(imagVec t j).re=0:=fun j=>imag_re _
  rw [mixture_eq P J s (motion_meas n hm) ib,mixture_eq P J s measurable_const ib]
  have eq:imag (coef n p t)=(∑j,imagVec t j)*(√(logSize n p):ℂ):=by
    simp only [imagVec,coef,imag,Complex.ofReal_mul,Complex.ofReal_sum,←sum_mul];ring
  simp only [change,eq,motion,Complex.ofReal_zero,mul_zero,Complex.exp_zero,one_mul,
    Complex.ofReal_mul,mul_assoc]

def smoothed (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (s:ℝ) (v:ℝ≥0) (R:Rows n p→ℝ) :=
  smDens (bothRows P n) (fun _=>1/2) (trial J s R) v

def densityChange (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (s:ℝ) (v:ℝ≥0) (h:Vec p→ℝ) (y:EuclideanSpace ℝ (Fin k)) :=
  smoothed P J s v (motion (n:=n) h) (WithLp.equiv 2 _ y) -
  smoothed P J s v (fun _:Rows n p=>0) (WithLp.equiv 2 _ y)

theorem density_cont (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (s:ℝ) (v:ℝ≥0) {h:Vec p→ℝ} (hm:Measurable h):
    Continuous (densityChange n P J s v h) := by
  have c {R:Rows n p→ℝ} (r:Measurable R):
      Continuous (fun y:EuclideanSpace ℝ (Fin k)=>smoothed P J s v R (WithLp.equiv 2 _ y)) :=
    (smDens_continuous _ _ measurable_const (integrable_const _) _
      (trial_meas J s r) v).comp (PiLp.continuous_equiv 2 _)
  exact (c (motion_meas n hm)).sub (c measurable_const)

theorem density_integrable (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (s:ℝ) {v:ℝ≥0} (hv:v≠0) {h:Vec p→ℝ} (hm:Measurable h):
    Integrable (tilted 0 (densityChange n P J s v h)) := by
  have i {R:Rows n p→ℝ} (r:Measurable R):
      Integrable (fun y:EuclideanSpace ℝ (Fin k)=>smoothed P J s v R (WithLp.equiv 2 _ y)) :=
    (PiLp.volume_preserving_equiv (Fin k)).integrable_comp_emb
      (EuclideanSpace.measurableEquiv (Fin k)).measurableEmbedding |>.mpr
      (smDens_integrable _ _ measurable_const (integrable_const _) _ (trial_meas J s r) hv)
  have g:Integrable (densityChange n P J s v h):=(i (motion_meas n hm)).sub (i measurable_const)
  unfold tilted;simpa using g.ofReal (𝕜:=ℂ)


theorem fourier_identity [NeZero n] (P:ProbabilityMeasure (Vec p)) (J:Fin k→Fin p)
    (s:ℝ) {v:ℝ≥0} (hv:v≠0) {h:Vec p→ℝ} (hm:Measurable h)
    (ξ:EuclideanSpace ℝ (Fin k)):
    ‖𝓕 (tilted 0 (densityChange n P J s v h)) ξ‖ =
      ‖change n P h (imagVec (fitFreq ξ)) s J (imag (coef n p (fitFreq ξ)))‖ *
        exp (-(2*π^2*(v:ℝ)*‖ξ‖^2)) := by
  have i (R:Rows n p→ℝ):Integrable (fun z=>|(1/2:ℝ)| *
      ∏ j:Fin k,exp ((0:Vec k) j * trial J s R z j)) (bothRows P n) := by simp
  have e:=fourier_smDens_diff (bothRows P n) (bothRows P n)
    (fun _=>1/2) measurable_const _ (trial_meas J s (motion_meas n hm))
    (fun _=>1/2) measurable_const _ (trial_meas J s measurable_const)
    hv 0 ξ (i _) (i (fun _=>0))
  have eq (j:Fin k):((0:Vec k) j:ℂ) - 2*π*ξ j*Complex.I=imagVec (fitFreq ξ) j := by
    simp [imagVec,fitFreq,imag]
  have e' :=congrArg norm e
  rw [norm_mul,norm_smoothing_factor] at e'
  simp_rw [eq] at e'
  rw [pair_diff P J s hm] at e'
  simpa only [Pi.zero_apply,Complex.ofReal_zero,zero_pow (by decide:2≠0),sum_const_zero,
    mul_zero,zero_div,exp_zero,one_mul] using e'

end OrdinaryWildThreeHalves.EvenFit.Motion
