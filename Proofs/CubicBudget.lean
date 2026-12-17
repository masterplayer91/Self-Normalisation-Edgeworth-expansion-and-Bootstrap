import FittedCubic
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification

theorem sup_fourth_le_sum {p:ℕ} [NeZero p] (x:Vec p) :
    ‖x‖^4≤∑i,|x i|^4 := by
  obtain ⟨j,hj,hm⟩:=Finset.exists_max_image Finset.univ (fun i:Fin p=>|x i|) Finset.univ_nonempty
  have norm:‖x‖≤|x j|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i=>by simpa only [Real.norm_eq_abs] using hm i (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) norm 4).trans (Finset.single_le_sum (f:=fun i=>|x i|^4) (fun i _=>by positivity) hj)

theorem sup_fourth {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 4 M):
    Integrable (fun x:Vec p=>‖x‖^4) (P:Measure _) ∧ (∫x:Vec p,‖x‖^4 ∂(P:Measure _))≤p*M:=by
  have im(i:Fin p):Integrable (fun x:Vec p=>|x i|^4) (P:Measure _):=by
    simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] using (mom i).1
  have b(i:Fin p):(∫x:Vec p,|x i|^4 ∂(P:Measure _))≤M:=by
    simpa only [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,rpow_natCast] using (mom i).2
  have is:=integrable_finset_sum Finset.univ (fun i _=>im i)
  have ia:Integrable (fun x:Vec p=>‖x‖^4) (P:Measure _):=by
    apply is.mono' (measurable_id.norm.pow_const (4:ℕ)).aestronglyMeasurable
    filter_upwards with x
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) 4)] using sup_fourth_le_sum x
  refine ⟨ia,(integral_mono ia is sup_fourth_le_sum).trans ?_⟩
  rw [integral_finset_sum _ (fun i _=>im i)]
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i))

theorem weak_fourth (a:ℝ)(an:0≤a): a≤1+a^4 ∧ a^3≤1+a^4:= by
  by_cases a1:a≤1
  · have c:=pow_le_one₀ an a1 (n:=3)
    constructor <;> nlinarith [sq_nonneg (a^2)]
  · have b:=pow_le_pow_right₀ (le_of_not_ge a1) (by decide : 3≤4)
    have z:=pow_le_pow_right₀ (le_of_not_ge a1) (by decide : 1≤4)
    simp only [pow_one] at z
    constructor <;> linarith

/-- Every cubic polynomial entry of the first fitted-coefficient bias changes
by at most C/n in a smooth face score. No sixth-moment estimate of the
empirical third moment is assumed. -/
theorem fourth_moment_cubic {p N:ℕ}[NeZero p](P:RowLaw p){M L:ℝ}
    (mom:momentBound P 4 M)(Lp:0≤L)(j k l:Fin p)
    (F:(Fin (N+1)→Vec p)→ℝ)(mf:Measurable F)(fb:∀x,|F x|≤1)
    {h:ℝ}(hp:0≤h)(v:Fin (N+1)→ℝ)
    (shift:∀i x,|faceContinuation (P:Measure _) F i x-v i|≤h*L*‖x‖):
    let T:=fun x:Vec p=>x j*x k*x l
    let γ:=∫x,T x ∂(P:Measure _)
    |(h/(N+1))* ∫x:(Fin (N+1)→Vec p),(∑i,(T (x i)-γ))*F x ∂Measure.pi (fun _=>(P:Measure _))| ≤
      h^2*L*(1+|γ|)*(1+p*M) := by
  intro T γ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨ip,pp⟩:=sup_fourth P mom
  have Tm:Measurable T:=by dsimp [T];fun_prop
  have raw(x:Vec p):|T x|≤‖x‖^3:=by
    have H(i:Fin p):|x i|≤‖x‖:= (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
    dsimp [T];rw [abs_mul,abs_mul,pow_succ,pow_succ,pow_one]
    gcongr <;> apply H
  have i0:Integrable (fun x:Vec p=>1+‖x‖^4) (P:Measure _):=(integrable_const _).add ip
  have it:Integrable T (P:Measure _):=i0.mono' Tm.aestronglyMeasurable (Filter.Eventually.of_forall (fun x=>(raw x).trans (weak_fourth _ (norm_nonneg _)).2))
  let d:=fun x=>T x-γ;let w:=fun x:Vec p=>L*(1+|γ|)*(1+‖x‖^4)
  have di:Integrable d (P:Measure _):=it.sub (integrable_const _)
  have dc:(∫x,d x ∂(P:Measure _))=0:=by dsimp [d,γ];rw [integral_sub it (integrable_const _)];simp
  have wi:Integrable w (P:Measure _):=i0.const_mul _
  have dw(i)(x):|d x| * |faceContinuation (P:Measure _) F i x-v i|≤h*w x:=by
    have dd: |d x|≤‖x‖^3+|γ|:=(abs_sub _ _).trans (add_le_add_right (raw x) _)
    have h3:‖x‖^3*‖x‖=‖x‖^4:=by ring
    have z:=mul_le_mul_of_nonneg_left (weak_fourth ‖x‖ (norm_nonneg x)).1 (abs_nonneg γ)
    have hc:(‖x‖^3+|γ|)*‖x‖≤(1+|γ|)*(1+‖x‖^4):=by nlinarith only [z,h3]
    apply (mul_le_mul dd (shift i x) (abs_nonneg _) (by positivity)).trans
    exact (show (‖x‖^3+|γ|)*(h*L*‖x‖)=(h*L)*((‖x‖^3+|γ|)*‖x‖) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hc (mul_nonneg hp Lp)).trans_eq (by dsimp [w];ring))
  have main:=marked_covariance (P:Measure _) F mf fb d w (Tm.sub measurable_const) di wi dc v hp dw
  apply main.trans
  have w0:L*(1+|γ|)≥0:=by positivity
  have maxe:(∫x,w x ∂(P:Measure _))≤L*(1+|γ|)*(1+p*M):=by
    dsimp [w];rw [integral_const_mul,integral_add (integrable_const _) ip];simp only [integral_const,measureReal_univ_eq_one,one_smul]
    exact mul_le_mul_of_nonneg_left (add_le_add_left pp 1) w0
  exact (mul_le_mul_of_nonneg_left maxe (sq_nonneg h)).trans_eq (by ring)
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.fourth_moment_cubic
