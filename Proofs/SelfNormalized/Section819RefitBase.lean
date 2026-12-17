import Theorem43SingleEven
import SelfNormalized.Section814ErrAssembly
import SelfNormalized.Section811Strip
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}

/-- The raw fourth-moment sum of a centered bootstrap column is
controlled before integrating over either the data or the multipliers. -/
theorem refit_fourth_path [NeZero n] (x:Rows n p) (w:Vec n) (J:Fin k→Fin p)
    (wb:∀i, |w i|≤B):
    blockFourth J (resample x w)≤(16*B^4)*blockFourth J x:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have q:(√(n:ℝ))^4=(n:ℝ)^2:=by
    rw [show (√(n:ℝ))^4=((√(n:ℝ))^2)^2 by ring,sq_sqrt np.le]
  unfold blockFourth
  rw [←mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ np.le
  rw [mul_sum]
  refine sum_le_sum ?_
  intro j _
  let y:Vec n:=fun i=>x i (J j)
  let a:Vec n:=fun i=>y i-(∑h,y h)/n
  have d:(∑i,a i^4)≤16*(∑i,y i^4):=by
    have r:=centered_fourth y
    simp only [div_pow,q,←sum_div] at r
    exact (div_le_div_iff_of_pos_right (by positivity:0<(n:ℝ)^2)).mp r
  calc
    _ = ∑i,w i^4*a i^4:=by simp [resample,a,y,mul_pow]
    _ ≤ ∑i,B^4*a i^4:=by
      refine sum_le_sum fun i _=>mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [←Even.pow_abs (by decide:Even 4) (w i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (wb i) _
    _ = B^4*∑i,a i^4:=by rw [mul_sum]
    _ ≤ B^4*(16*(∑i,y i^4)):=mul_le_mul_of_nonneg_left d (by positivity)
    _ = _:=by unfold y;ring

theorem refit_fourth [NeZero n] (wt:weightClass ν B)
    {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U) (J:Fin k→Fin p):
    Charge ((sample P n).prod (sample ν n)) (fun z=>blockFourth J (resample z.1 z.2))
      (k*(16*B^4*M)):=by
  let μ:=(sample P n).prod (sample ν n)
  let G:=fun z:Rows n p × Vec n=>blockFourth J (resample z.1 z.2)
  let F:=fun z:Rows n p × Vec n=>(16*B^4)*blockFourth J z.1
  have gm:Measurable G:=by unfold G blockFourth resample;fun_prop
  have gn:∀z,0≤G z:=fun _=>block_nn ..
  have b:=fourth_mark_mean (n:=n) P J (fun j=>(data.1 (J j)).2.2)
  have fi:Integrable F μ:=by
    simpa only [mul_one] using (b.1.const_mul (16*B^4)).mul_prod
      (integrable_const (μ:=sample ν n) (1:ℝ))
  have wb:∀ᵐ w ∂ sample ν n, ∀i,|w i|≤B:=ae_all_iff.mpr fun i=>Section811.coord_ae wt.2.2 i
  have d:G≤ᵐ[μ] F:=by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae wb] with z hw
    exact refit_fourth_path z.1 z.2 J hw
  have gi:Integrable G μ:=fi.mono' gm.aestronglyMeasurable (d.mono fun z hz=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (gn z)];exact hz)
  refine ⟨gm,gn,gi,(integral_mono_ae gi fi d).trans ?_⟩
  rw [integral_prod F fi]
  simp [F,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left b.2 (by positivity:0≤16*B^4)).trans_eq (by ring)

theorem mean_by_fourth [NeZero n] (x:Rows n p) (J:Fin k→Fin p) (j:Fin k):
    av J x j^2≤1+blockFourth J x:=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have h:(∑i,x i (J j)^2)≤(n:ℝ)+∑a,∑i,x i (J a)^4:=by
    have e:=sum_le_sum (s:=univ) (fun i _=>show x i (J j)^2≤1+x i (J j)^4 by
      nlinarith only [sq_nonneg ((x i (J j))^2-1),sq_nonneg (x i (J j))])
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at e
    exact e.trans (add_le_add le_rfl (single_le_sum (f:=fun a=>∑i,x i (J a)^4)
      (fun _ _=>by positivity) (mem_univ j)))
  rw [av,div_pow,blockFourth]
  apply (div_le_iff₀ (by positivity:0<(n:ℝ)^2)).mpr
  apply (EvenFit.sum_sq (fun i=>x i (J j))).trans
  exact (mul_le_mul_of_nonneg_left h np.le).trans_eq (by field_simp;ring)

/-- Integrate over the first wild sample at fixed data. Mean zero
eliminates all off-diagonal terms in the product of the two sums. -/
theorem conditional_av [NeZero n] (wt:weightClass ν B) (x:Rows n p) (J:Fin k→Fin p) (j:Fin k):
    (∫w, (av J (resample x w) j)^2 ∂ sample ν n)≤
      (∑i,x i (J j)^2)/(n:ℝ)^2:=by
  let y:Vec n:=fun i=>x i (J j)
  let d:Vec n:=fun i=>y i-(∑i,y i)/n
  have eq(w:Vec n):av J (resample x w) j=(∑i,d i*w i)/n:=by
    unfold av resample d y
    congr 1;exact sum_congr rfl fun _ _=>mul_comm ..
  simp_rw [eq,div_pow]
  have e:=Section811.weighted_sum_sq (fun v=>v) measurable_id wt.2.2 wt.1 d
  rw [wt.2.1,mul_one] at e
  rw [integral_div,e]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  unfold d
  rw [Section811.sum_centered_sq (NeZero.pos n)]
  exact sub_le_self _ (by positivity)

end OrdinaryWildThreeHalves.EvenFit.One
