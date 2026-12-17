import IntegratedSignedResponse
open MeasureTheory Finset Real Set Filter Matrix
open scoped ContDiff BigOperators Topology
noncomputable section
namespace SelfNormalized.CubeTensorMoments
open Experiments Specification

/-- Squaring a third population or empirical moment costs one sixth moment,
including when components of a row are arbitrarily dependent. -/
theorem third_squared {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(j:Slots p 3):
    (moment P 3 j)^2≤p*M:=by
  let μ:Measure (Vec p):=P
  let f:=fun x:Vec p=>mark 3 x j
  let g:=fun x:Vec p=>∑c,|x c|^6
  have im(c:Fin p):Integrable (fun x:Vec p=>|x c|^6) μ:=by simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using (mom c).1
  have mb(c:Fin p):(∫x:Vec p,|x c|^6 ∂μ)≤M:=by simpa only [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast] using (mom c).2
  have ig:Integrable g μ:=integrable_finset_sum _ (fun c _=>im c)
  have boundary(x:Vec p): (f x)^2≤g x:=by
    have ma:|f x|≤‖x‖^3:=by
      unfold f mark;rw [abs_prod]
      simpa using prod_le_prod (s:=univ) (g:=fun _:Fin 3=>‖x‖) (fun _ _=>abs_nonneg _) (fun v _=>norm_le_pi_norm x (j v))
    obtain ⟨c,hc,hm⟩:=exists_max_image univ (fun c:Fin p=>|x c|) univ_nonempty
    have xn:‖x‖≤|x c|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr (fun i=>by simpa [Real.norm_eq_abs] using hm i (mem_univ i))
    have p6:|x c|^6≤g x:=single_le_sum (f:=fun c=>|x c|^6) (fun i _=>by positivity) hc
    have m2:=pow_le_pow_left₀ (abs_nonneg _) ma 2
    rw [sq_abs,←pow_mul] at m2; exact m2.trans ((pow_le_pow_left₀ (norm_nonneg _) xn 6).trans p6)
  have m:f=fun x=>mark 3 x j:=rfl
  have fm:Measurable f:=by unfold f mark;fun_prop
  have fi:Integrable f μ:=mark_int P mom (by decide:3≤6) j
  have isq:Integrable (fun x=>(f x)^2) μ:=ig.mono' (fm.pow_const _).aestronglyMeasurable (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))] using boundary x))
  let b:=moment P 3 j
  have hi:(∫x,f x ∂μ)=b:=rfl
  have va:0≤∫x,(f x-b)^2 ∂μ:=integral_nonneg (fun x=>sq_nonneg _)
  have ex:(fun x=>(f x-b)^2)=fun x=>(f x)^2-(2*b)*f x+b^2:=by funext x;ring
  have subI:Integrable (fun x=>(f x)^2-2*b*f x) μ:=isq.sub (fi.const_mul (2*b))
  rw [ex,integral_add subI (integrable_const (b^2)),integral_sub isq (fi.const_mul (2*b)),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,hi] at va
  have le:=integral_mono isq ig boundary
  have fin:(∫x,g x ∂μ)≤p*M:=by unfold g;rw [integral_finset_sum _ (fun i _=>im i)];simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>mb i)
  change b^2≤p*M;linarith only [va,le,fin]

theorem cubic_contraction_abs {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)(g:Slots p 3→Slots p 3→ℝ):
    |bil g (moment P 3) (moment P 3)|≤(∑c,∑d,|g c d|)*(p*M):=by
  let t:=moment P 3
  have sd(c d:Slots p 3):|t c*t d|≤p*M:=by
    have h:=third_squared P mom c;have h':=third_squared P mom d
    have b:=sq_nonneg (|t c|-|t d|)
    change (t c)^2≤_ at h;change (t d)^2≤_ at h'
    rw [abs_mul]; nlinarith only [b,h,h',sq_abs (t c),sq_abs (t d)]
  unfold bil
  apply (abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro c _
  apply (abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum;intro d _
  rw [mul_assoc,abs_mul]
  exact mul_le_mul_of_nonneg_left (sd c d) (abs_nonneg _)
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.cubic_contraction_abs
