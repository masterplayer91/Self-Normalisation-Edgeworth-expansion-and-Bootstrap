import ScalarNormalScore
import ScalarFourierJoin
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open GaussianSymbols ScalarEdgeworth CriticalProducts ShiftedInversion ProjectedSandwich
set_option maxHeartbeats 800000

def scalarUpper (weak:Bool)(x:ℝ):Set ℝ:=if weak then Ici x else Ioi x

theorem scalarUpper_meas (w:Bool)(x:ℝ):MeasurableSet (scalarUpper w x):=by cases w <;>simp [scalarUpper]

theorem upper_event (weak:Bool)(x:ℝ): event (k:=1) (fun _=>!weak) (fun _=>x) = upper weak x:=by
  ext y;cases weak <;>simp [event,upper,WildFourier.face,Fin.forall_fin_one]

theorem scalar_noisy (weak:Bool)(x σ d:ℝ) (y:ShiftedInversion.V 1):
    noisy (freq 1) (fun j z=>σ*z j) (fun _=>!weak) (fun _=>x) d y =
     (freq 1).real {z|y+σ • z∈upper weak (x-d)}:=by
  apply congrArg (fun S=>(freq 1).real S)
  ext z;cases weak <;>simp [WildFourier.face,upper,Fin.forall_fin_one] <;>constructor <;>intro h <;>linarith

theorem noise_kernel_meas (weak:Bool)(x σ d:ℝ):
    Measurable (noisy (freq 1) (fun j z=>σ*z j) (fun _=>!weak) (fun _=>x) d):=by
  simp_rw [funext (scalar_noisy weak x σ d)]
  let S:Set (ShiftedInversion.V 1 × ShiftedInversion.V 1):={w|w.1+σ • w.2∈upper weak (x-d)}
  have m:MeasurableSet S:=(upper_meas ..).preimage (measurable_fst.add (measurable_const.smul measurable_snd))
  exact (measurable_measure_prodMk_left (ν:=freq 1) m).ennreal_toReal

theorem remove_scalar {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (X:Ω→ℝ) (xm:Measurable X) (β x a:ℝ) (weak:Bool) {σ d H:ℝ} (ap:0<a) (sp:0<σ) (dp:0<d) (H0:0≤H)
    (tx:Integrable (fun y=>Real.exp (a*X y)) μ) :
    let F:=fun (y:Ω) (_:Fin 1)=>X y
    let Fg:=fun (y:ℝ) (_:Fin 1)=>y
    let Q:=tangentScore β x
    let Fd:=fun v:ShiftedInversion.V 1=> transform μ (fun _=>1) F (fun _=>a) (σ⁻¹ • v)-
        transform normal Q Fg (fun _=>a) (σ⁻¹ • v)
    (sqrt (2*π)*σ)⁻¹*(∫v,‖Fd v‖ ∂freq 1)≤H →
    |μ.real (X ⁻¹' scalarUpper weak x)-survival normal x+β*(1+2*x^2)*ScalarEdgeworth.density x/6|≤
      H*Real.exp (σ^2*a^2/2-a*x+a*d)/a+σ^2/d^2+
      sqrt (3*(1+β^2/6+β^2*x^2/2))*(sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*d)))+σ^2/d^2):=by
  intro F Fg Q Fd lim
  let P:=μ.map F
  let G:=normal.map Fg
  let g:=fun y:ShiftedInversion.V 1=>Q (y 0)
  let nx:=fun (b:ℝ)=>noisy (freq 1) (fun j z=>σ*z j) (fun _=>!weak) (fun _=>x) b
  have fm:Measurable F:=measurable_pi_lambda _ fun _=>xm
  have gm:Measurable Fg:=measurable_pi_lambda _ fun _=>measurable_id
  have mm:Measurable g:=by dsimp [g,Q,tangentScore];fun_prop
  have mq:Measurable Q:=by change Measurable (fun y:ℝ=>1+β*((y^3-3*y)/6-x*(y^2-1)/2));fun_prop
  letI :IsProbabilityMeasure P:=isProbabilityMeasure_map fm.aemeasurable
  letI :IsProbabilityMeasure G:=isProbabilityMeasure_map gm.aemeasurable
  have marginal(j:Fin 1):G.map (fun y=>y j)=gaussianReal 0 1:=by
    dsimp only [G];rw [Measure.map_map (measurable_pi_apply j) gm];exact Measure.map_id
  have lp:MemLp g 2 G:=(memLp_map_measure_iff mm.aestronglyMeasurable gm.aemeasurable).mpr (score_lp ..)
  let width:=H*Real.exp (σ^2*a^2/2-a*x+a*d)/a
  have smooth(b:ℝ)(hit:b∈({-d,d}:Set ℝ)):
     |(∫y,nx b y ∂P)-∫y,g y*nx b y ∂G|≤width:=by
    have mb:=noise_kernel_meas weak x σ b
    rw [show (∫y,nx b y ∂P)=∫y,nx b (F y) ∂μ from integral_map fm.aemeasurable mb.aestronglyMeasurable,
      show (∫y,g y*nx b y ∂G)=∫y,g (Fg y)*nx b (Fg y) ∂normal from integral_map gm.aemeasurable (mm.mul mb).aestronglyMeasurable]
    simp only [nx,scalar_noisy]
    have s:=smoothed_scalar_inversion μ normal (fun _=>1) Q X id measurable_const mq (integrable_const _) ((score_lp ..).integrable (by norm_num)) xm measurable_id
        a σ (x-b) H ap sp H0 weak (by simpa using tx) (score_tilt_I _ _ _ ap) lim
    simp only [one_mul] at s
    apply s.trans;apply div_le_div_of_nonneg_right _ ap.le;apply mul_le_mul_of_nonneg_left _ H0;apply Real.exp_le_exp.mpr
    have bd:b≤d:=by rcases hit with e|e;rw [e];linarith;exact (Set.mem_singleton_iff.mp e).le
    linarith only [mul_le_mul_of_nonneg_left bd ap.le]
  have rm:=remove_noise P G (freq 1) marginal g lp (fun j z=>σ*z j) (fun i=>measurable_const.mul (measurable_pi_apply i))
      (fun _=>!weak) (fun _=>x) dp.le width smooth
  have rn:=ProjectedSandwich.noise_tail (k:=1) (σ:=σ) dp
  simp only [Nat.cast_one,one_mul] at rm rn
  have e1:P.real (event (k:=1) (fun _=>!weak) (fun _=>x))=μ.real (X ⁻¹' scalarUpper weak x):=by
    rw [upper_event,show P.real (upper weak x)=μ.real (F ⁻¹' upper weak x) from congrArg ENNReal.toReal (Measure.map_apply fm (upper_meas ..))]
    cases weak <;>rfl
  have e2:(∫y in event (k:=1) (fun _=>!weak) (fun _=>x),g y ∂G)=survival normal x-β*(1+2*x^2)*ScalarEdgeworth.density x/6:=by
    rw [upper_event,setIntegral_map (upper_meas ..) mm.aestronglyMeasurable gm.aemeasurable]
    cases weak <;>first | exact score_Gtail β x false | exact score_Gtail β x true
  rw [e1,e2,sub_sub_eq_add_sub] at rm
  have sq:(∫y,(g y)^2 ∂G)≤3*(1+β^2/6+β^2*x^2/2):=by
    rw [show (∫y,(g y)^2 ∂G)=∫y,(g (Fg y))^2 ∂normal from integral_map gm.aemeasurable (mm.pow_const 2).aestronglyMeasurable]
    exact (score_sq ..).2
  let edge:=sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*d)))
  have k:=mul_le_mul (sqrt_le_sqrt sq) (add_le_add_left rn edge) (add_nonneg (sqrt_nonneg _) (show 0≤(freq 1).real {z|∃j,d < |σ*z j|} from ENNReal.toReal_nonneg)) (sqrt_nonneg _)
  rw [show μ.real (X ⁻¹' scalarUpper weak x)-survival normal x+β*(1+2*x^2)*ScalarEdgeworth.density x/6=μ.real (X ⁻¹' scalarUpper weak x)+β*(1+2*x^2)*ScalarEdgeworth.density x/6-survival normal x by ring]
  exact rm.trans (add_le_add (add_le_add_left rn width) k)
end SelfNormalized.ScalarTangent
