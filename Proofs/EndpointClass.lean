import EndpointTruncation
open MeasureTheory Set Finset Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalEndpoint
open Experiments Specification EmpiricalRankEvents

/-- Entrywise covariance perturbations cost p times their size in the spectral bound. -/
theorem spectral_perturb {p:ℕ} (P Q:RowLaw p) {κ K e:ℝ} (sp:spectralBounds P κ K)
    (entries:∀i j,|correl Q i j-correl P i j|≤e) :
    spectralBounds Q (κ-p*e) (K+p*e) := by
  intro z
  let V (L:RowLaw p):=∑i,∑j,z i*correl L i j*z j
  let s:=∑i,(z i)^2
  have delta : V Q - V P = ∑i,∑j,z i*(correl Q i j-correl P i j)*z j := by
    unfold V;simp [mul_sub,sub_mul,Finset.sum_sub_distrib]
  have est (i j:Fin p) :
      |z i*(correl Q i j-correl P i j)*z j|≤e*((z i)^2+(z j)^2)/2 := by
    have ee : 0≤e := (abs_nonneg _).trans (entries i j)
    rw [abs_mul,abs_mul]
    have h:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (entries i j) (abs_nonneg (z i))) (abs_nonneg (z j))
    have h2:=mul_nonneg ee (sq_nonneg (|z i|-|z j|))
    nlinarith only [h,h2,sq_abs (z i),sq_abs (z j),congrArg (fun t:ℝ=>e*t) (sq_abs (z i)),congrArg (fun t:ℝ=>e*t) (sq_abs (z j))]
  have b : |V Q-V P|≤(p*e)*s := by
    rw [delta]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (Finset.sum_le_sum (fun i _=> (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _=>est i j)))).trans_eq
    simp only [←Finset.sum_div,←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,s,←Finset.mul_sum];ring
  have h:=abs_le.mp b
  have orig:κ*s≤V P ∧ V P≤K*s :=sp z
  change (κ-↑p*e)*s≤V Q ∧ V Q≤(K+↑p*e)*s
  constructor <;> nlinarith only [h.1,h.2,orig.1,orig.2]

/-- One explicit comparison law satisfies the statistical, spectral, moment,
and frequency requirements at once. At the ordinary endpoint the frequency
implication can simply be omitted. -/
theorem truncated_class {p:ℕ} [NeZero p] (P:RowLaw p) {q M u κ K:ℝ} (hq:2≤q)
    (std:standardRows P) (mom:momentBound P q M) (spec:spectralBounds P κ K)
    (hu:0<u) (budget:1+(p:ℝ)*M≤u^q) :
    let B:=1+(p:ℝ)*M
    let e:=3*B*u^(2-q)
    ∃ Q:RowLaw p,
      (∫x:Vec p,x ∂(Q:Measure (Vec p)))=0 ∧ (∀ᵐ x ∂(Q:Measure (Vec p)),‖x‖≤u) ∧
      momentBound Q q (M+3*B) ∧ spectralBounds Q (κ-p*e) (K+p*e) ∧
      (∀d b ρ,liftGap P d b ρ → liftGap Q d b (ρ+4*(B/u^q))) ∧
      (∀ (n:ℕ) [NeZero n] (j:Method) {η a:ℝ}, 0<η → η≤1/2 → a∈Icc η (1-η) →
        |coverage P (rule (n:=n) j η) a-coverage Q (rule (n:=n) j η) a|≤2*(n:ℝ)*(B/u^q)) := by
  intro B e
  obtain ⟨Q,mean,supp,cov,phase,cmp⟩:=common_bounded_parent P (by linarith) std mom hu budget
  have pos:0≤q:=by linarith
  have bound (x:Vec p) (i:Fin p): |x i|≤‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  refine ⟨Q,mean,supp,?_,?_,?_,cov⟩
  · intro i
    have m:Measurable (fun x:Vec p=>|x i|^q):=(measurable_pi_apply i).abs.pow_const q
    have d (x:Vec p):abs (|x i|^q)≤‖x‖^q:= by
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)];exact Real.rpow_le_rpow (abs_nonneg _) (bound x i) pos
    have hi:Integrable (fun x:Vec p=>|x i|^q) (Q:Measure (Vec p)):=by
      apply (integrable_const (μ:=(Q:Measure (Vec p))) (u^q)).mono' m.aestronglyMeasurable
      filter_upwards [supp] with x hx
      exact (d x).trans (Real.rpow_le_rpow (norm_nonneg _) hx pos)
    have err:=cmp q (by linarith) le_rfl _ m d
    rw [sub_self,Real.rpow_zero,mul_one] at err
    exact ⟨hi,by dsimp [B];linarith [le_abs_self ((∫x:Vec p,|x i|^q ∂(Q:Measure (Vec p)))-(∫x:Vec p,|x i|^q ∂(P:Measure (Vec p)))),(mom i).2]⟩
  · apply spectral_perturb P Q spec
    intro i j
    apply cmp 2 (by norm_num) hq (fun x=>x i*x j) (by fun_prop)
    intro x
    rw [abs_mul,Real.rpow_two,pow_two]
    exact mul_le_mul (bound x i) (bound x j) (abs_nonneg _) (norm_nonneg _)
  · intro d b ρ gap t ht
    let f (x:Vec p):=Complex.exp (Complex.I*((∑e∈liftIndices p d,t e*(∏j,(x j)^(e j:ℕ))):ℝ))
    have mf : Measurable f:=by dsimp only [f];fun_prop
    have nf (x:Vec p):‖f x‖≤1:=by unfold f;rw [mul_comm Complex.I];exact (Complex.norm_exp_ofReal_mul_I _).le
    have h:=phase f mf nf
    have base:‖∫x,f x ∂(P:Measure (Vec p))‖≤ρ:=gap t ht
    have t1 := norm_add_le ((∫x,f x ∂(Q:Measure (Vec p)))-(∫x,f x ∂(P:Measure (Vec p)))) (∫x,f x ∂(P:Measure (Vec p)))
    rw [sub_add_cancel] at t1
    exact t1.trans (by linarith [h,base])
end SelfNormalized.EmpiricalEndpoint
#print axioms SelfNormalized.EmpiricalEndpoint.truncated_class
