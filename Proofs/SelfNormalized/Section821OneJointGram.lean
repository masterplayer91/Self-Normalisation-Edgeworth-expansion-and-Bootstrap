import SelfNormalized.Section821OneProjected

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open RefitGram
theorem gram_noise_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (wt:weightClass ν B)
    (data:dataClass P M κ U) (j l:Fin p):
    Charge ((sample P n).prod (sample ν n)) (fun z=>gramNoise id z.1 z.2 j l^2)
      ((B^2+1)^2*(M/n)):=by
  let m:=fun (x:Rows n p) i=>x i j*x i l/n
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hh(i:Fin n):Charge (sample P n) (fun x=>m x i^2) (M/n^2):=by
    have d:=Section813.rowMoment_pair data j l
    have z:=(d.sq.comp (sample_row_preserving P i)).div (sq_nonneg (n:ℝ))
    simp only [m,div_pow]
    exact ⟨by fun_prop,fun _=>by positivity,z.integrable,z.le⟩
  have g:Charge (sample P n) (fun x=>∑i,m x i^2) (M/n):=by
    have h:=sum_charge (f:=fun i (x:Rows n p)=>m x i^2) hh
    exact ⟨h.meas,h.nn,h.int,h.est.trans_eq (by field_simp;ring)⟩
  let f:=fun z:ℝ=>z^2-1
  have fm:Measurable f:=by unfold f;fun_prop
  have b:∀ᵐ z ∂(ν:Measure ℝ),|f z|≤B^2+1:=by
    filter_upwards [wt.2.2] with z hz
    refine (abs_sub ..).trans (add_le_add ?_ abs_one.le)
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) hz _
  have i:Integrable f (ν:Measure ℝ):=(integrable_const (B^2+1)).mono'
    fm.aestronglyMeasurable (b.mono fun _ h=>by rw [Real.norm_eq_abs];exact h)
  have e:(∫z,f z ∂(ν:Measure ℝ))=0:=by
    have c:Integrable (fun z:ℝ=>z^2) (ν:Measure ℝ):=by
      rw [show (fun z:ℝ=>z^2)=f+(fun _:ℝ=>1) by funext x;simp [f]]
      exact i.add (integrable_const (1:ℝ))
    unfold f;rw [integral_sub c (integrable_const _),wt.2.1];simp
  have d:∀ᵐ z ∂(ν:Measure ℝ),f z^2≤(B^2+1)^2:=
    b.mono fun z h=>sq_le_sq.mpr (h.trans (le_abs_self _))
  have m0:Integrable (fun z=>f z^2) (ν:Measure ℝ):=(integrable_const ((B^2+1)^2)).mono'
    (fm.pow_const _).aestronglyMeasurable (d.mono fun z h=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f z))] using h)
  have v:=(integral_mono_ae m0 (integrable_const _) d)
  rw [integral_const,measureReal_univ_eq_one,one_smul] at v
  have eq(x:Rows n p)(w:Vec n):gramNoise id x w j l=∑i,m x i*f (w i):=by
    simp only [gramNoise,id_eq,m,f,sum_div]
    exact sum_congr rfl fun _ _=>by ring
  simp_rw [eq]
  refine charge_prod (g.mul (sq_nonneg (B^2+1))) (by unfold m f;fun_prop)
    (fun _=>sq_nonneg _) ?_ ?_
  · intro x
    apply coord_bdd_integrable (C:=(∑i,|m x i| *(B^2+1))^2) (by unfold m f;fun_prop)
    have bw:∀ᵐ w ∂sample ν n,∀i,|f (w i)|≤B^2+1:=ae_all_iff.mpr fun i=>coord_ae b i
    filter_upwards [bw] with w h
    rw [abs_of_nonneg (sq_nonneg _),←sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)) 2
    intro i _;rw [abs_mul];exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)
  · intro x
    exact (weighted_sum_sq f fm b e (m x)).le.trans ((mul_le_mul_of_nonneg_left v
      (by positivity)).trans_eq (mul_comm ..))

def jointGramCost (M B:ℝ):=2*(M+(B^2+1)^2*M)

theorem gram_sum_charge [NeZero n] {P:ProbabilityMeasure (Vec p)} (wt:weightClass ν B)
    (data:dataClass P M κ U) (j l:Fin p):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>(gramDiff P z.1+gramNoise id z.1 z.2) j l ^2) (jointGramCost M B/n):=by
  have h:=((One.lift_charge (sample ν n) (raw_charge (n:=n) data id j l)).add
    (gram_noise_charge wt data j l)).mul (by norm_num:(0:ℝ)≤2)
  rw [show jointGramCost M B/n=2*(M/n+(B^2+1)^2*(M/n)) by unfold jointGramCost;ring]
  refine charge_mono h (by simp only [gramDiff,Pi.add_apply,Pi.sub_apply,raw,gramNoise];fun_prop)
    (fun _=>sq_nonneg _) ?_
  intro z
  change ((raw id z.1 j l-pop id P j l)+gramNoise id z.1 z.2 j l)^2≤_
  linarith only [sq_nonneg ((raw id z.1 j l-pop id P j l)-gramNoise id z.1 z.2 j l)]

end OrdinaryWildThreeHalves.EvenFit.One
