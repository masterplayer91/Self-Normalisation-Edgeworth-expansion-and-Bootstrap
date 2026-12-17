import WordLog

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk
open Specification Experiments

theorem sample_coefficient_scale {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (h:ℂ) (A B:Ω→ℂ) (d:ℕ) :
    markedRowCoefficient μ (fun x=>h*A x) (fun x=>h^2*B x) d = h^d*markedRowCoefficient μ A B d := by
  unfold markedRowCoefficient
  change (∑'j:rowDegree d,_) = h^d*∑'j:rowDegree d,_
  simp only [tsum_fintype,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [←integral_const_mul]
  apply integral_congr_ae;filter_upwards with x
  have jd:j.val.1+2*j.val.2=d:=j.property
  rw [show h^d=h^(j.val.1+2*j.val.2) from congrArg (fun r:ℕ=>h^r) jd.symm,pow_add,pow_mul,mul_pow,mul_pow];ring

theorem compose_homogeneous (o a:ℕ→ℂ) (h:ℂ) (d:ℕ):
    scalarCompose o (fun i=>h^i*a i) d=h^d*scalarCompose o a d := by
  unfold scalarCompose;rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro u _
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,u.sum_blocksFun];ring

theorem coefficient_map {Ω Λ:Type*} [MeasurableSpace Ω] [MeasurableSpace Λ] (μ:Measure Ω)
    (Y:Ω→Λ) (hy:Measurable Y) (A B:Λ→ℂ) (ha:Measurable A) (hb:Measurable B) (d:ℕ) :
    markedRowCoefficient (μ.map Y) A B d=markedRowCoefficient μ (A ∘ Y) (B ∘ Y) d := by
  unfold markedRowCoefficient
  apply tsum_congr;intro i
  apply integral_map hy.aemeasurable
  exact (((ha.pow_const _).div_const _).mul ((hb.pow_const _).div_const _)).aestronglyMeasurable

theorem sourceSlots_meas {p} (z:Slot p→ℂ) (b:Bool) : Measurable (projectSlots feature z b) := by
  unfold projectSlots;apply Finset.measurable_sum;intro i _
  apply Measurable.const_mul
  apply Complex.continuous_ofReal.measurable.comp
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,feature,Sum.elim_inl,Sum.elim_inr] <;>fun_prop

theorem logRow_projection_map {p} (P:RowLaw p) (Y:Vec p→Vec p) (hy:Measurable Y) {K:ℝ} (hK:0≤K)
    (bound:∀x i,‖feature (Y x) i‖≤K) (z:Slot p→ℂ) (d:ℕ):
    termsAt z (logRow (P.map hy.aemeasurable) d)=
    scalarCompose logTaylor (markedRowCoefficient (P:Measure (Vec p))
      ((projectSlots feature z false) ∘ Y) ((projectSlots feature z true) ∘ Y)) d := by
  have m (i:Slot p):Measurable (fun x:Vec p=>feature x i) := by
    cases i <;>simp only [feature,Sum.elim_inl,Sum.elim_inr] <;>fun_prop
  have bd:∀ᵐ x ∂((P.map hy.aemeasurable):Measure (Vec p)),∀i,‖feature x i‖≤K :=
    Filter.eventually_all.mpr (fun i=>(ae_map_iff hy.aemeasurable (measurableSet_le (m i).norm (measurable_const (a:=K)))).mpr
      (ae_of_all _ (fun x=>bound x i)))
  rw [eval_logRow]
  apply Finset.sum_congr rfl;intro u _
  congr 1;apply Finset.prod_congr rfl;intro i _
  dsimp only
  rw [rowPlus_projection _ hK bd,if_neg (Nat.ne_of_gt (u.one_le_blocksFun i))]
  exact coefficient_map _ Y hy _ _ (sourceSlots_meas z false) (sourceSlots_meas z true) _

/-- Genuine homogeneous finite iid coefficient as the exponential of the
literal Specification.logRow word polynomial, after a bounded componentwise
cutoff (or any measurable bounded feature map), including normalization
of each channel by its own power of h. -/
theorem iid_sample_logRow {p} (P:RowLaw p) (Y:Vec p→Vec p) (hy:Measurable Y) {K:ℝ} (hK:0≤K)
    (bound:∀x i,‖feature (Y x) i‖≤K) (z:Slot p→ℂ) (h:ℂ) (n d:ℕ) (G:ℂ):
    let S:=fun x=>h*projectSlots feature z false (Y x)
    let B:=fun x=>h^2*projectSlots feature z true (Y x)
    markedRowCoefficient (Measure.pi fun _:Fin n=>(P:Measure (Vec p))) (fun x=>∑i,S (x i))
        (fun x=>(∑i,B (x i))-G/2) d =
      scalarCompose expTaylor (fun r=>(n:ℂ)*h^r*termsAt z (logRow (P.map hy.aemeasurable) r)
                                      -if r=2 then G/2 else 0) d := by
  intro S B
  let L:=∑ j:Slot p,‖z j‖*K
  have L0:0≤L:=Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) hK)
  have br (b:Bool) (x:Vec p) : ‖projectSlots feature z b (Y x)‖≤L := by
    unfold projectSlots L;apply (norm_sum_le ..).trans;rw [Fintype.sum_sum_type]
    cases b
    · refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) hK)))
      intro i _;simp only [Bool.false_eq_true,if_false,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (bound x _) (norm_nonneg _)
    · refine (Finset.sum_le_sum ?_).trans (le_add_of_nonneg_left (Finset.sum_nonneg (fun _ _=>mul_nonneg (norm_nonneg _) hK)))
      intro i _;simp only [if_true,norm_mul,Complex.norm_real]
      exact mul_le_mul_of_nonneg_left (bound x _) (norm_nonneg _)
  let H:ℝ:=(‖h‖+‖h^2‖)*L
  have sb (x:Vec p):‖S x‖≤H ∧ ‖B x‖≤H := by
    constructor
    · exact (norm_mul ..).le.trans (mul_le_mul (le_add_of_nonneg_right (norm_nonneg _)) (br false x) (norm_nonneg _) (by positivity))
    · exact (norm_mul ..).le.trans (mul_le_mul (le_add_of_nonneg_left (norm_nonneg _)) (br true x) (norm_nonneg _) (by positivity))
  rw [iid_homogeneous_cumulant (P:Measure (Vec p)) n S B (((sourceSlots_meas z false).comp hy).const_mul _) (((sourceSlots_meas z true).comp hy).const_mul _)
        H (by unfold H;positivity) sb]
  let A':=(projectSlots feature z false) ∘ Y
  let B':=(projectSlots feature z true) ∘ Y
  have eq: (markedRowCoefficient (P:Measure (Vec p)) S B)=fun i=>h^i*markedRowCoefficient (P:Measure (Vec p)) A' B' i :=
    funext (sample_coefficient_scale _ h A' B')
  unfold iidCumulantCoefficient
  rw [eq]
  simp only [compose_homogeneous,logRow_projection_map P Y hy hK bound z,A',B',mul_assoc]
end SelfNormalized.ProjectionDisk
