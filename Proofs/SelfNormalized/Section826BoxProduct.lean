import SelfNormalized.Section826WeightSynthesis
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

abbrev NumSpace (p:ℕ) := degreeSlots p 1→ℝ
abbrev ScatterSpace (p:ℕ) := degreeSlots p 2→ℝ

def numWave (s y:NumSpace p):ℂ:= Complex.exp (↑(∑i,s i*y i)*Complex.I)
def rectFourier (s d:NumSpace p):ℂ:=
  ∫u in Icc (-d) d, Complex.exp (-((↑(∑i,s i*u i):ℂ)*Complex.I))

def boxProfile (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (ψ:ScatterSpace p→NumSpace p) (z:RankPlane p):ℂ:=
  (χ z.2:ℂ)*w z.1*rectFourier z.1 (ψ z.2)

structure KernelLaw (n:ℕ) (T:ℝ) (w:NumSpace p→ℂ) (K:NumSpace p→ℝ):Prop where
  wc:Continuous w
  wi:Integrable w
  bd:∀s,‖w s‖≤1
  cut:∀s,(n:ℝ)^4≤‖s‖ → w s=0
  kc:Continuous K
  ki:Integrable K
  nn:∀y,0≤K y
  mass:(∫y,K y)=1
  tail:(∫y in {y|1/(n:ℝ)^2≤‖y‖},K y)≤T/(n:ℝ)^2
  inv:∀y,(∫s,w s*numWave s y)=(K y:ℂ)

variable {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {T:ℝ}

theorem numWave_split (s y u:NumSpace p):
    numWave s (y-u)=Complex.exp (-((↑(∑i,s i*u i):ℂ)*Complex.I))*numWave s y:=by
  simp only [numWave,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib,Complex.ofReal_sub,
    ←Complex.exp_add]
  congr 1;ring

theorem box_product (q:KernelLaw n T w K) (d y:NumSpace p):
    (∫s,w s*rectFourier s d*numWave s y) = ∫u in Icc (-d) d,(K (y-u):ℂ):=by
  let S:=Icc (-d) d
  let μ:Measure (NumSpace p):=volume.restrict S
  letI:IsFiniteMeasure μ:=⟨by
    unfold μ S
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact isCompact_Icc.measure_lt_top⟩
  let F:=fun s u=>w s*numWave s (y-u)
  have fc:Continuous (Function.uncurry F):=by
    have := q.wc
    unfold Function.uncurry F numWave
    fun_prop
  have fi:Integrable (Function.uncurry F) (volume.prod μ):=by
    refine (q.wi.norm.mul_prod (integrable_const (μ:=μ) (1:ℝ))).mono'
      fc.measurable.aestronglyMeasurable ?_
    filter_upwards with z
    simp only [Function.uncurry,F,numWave,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,le_refl]
  have inner (s:NumSpace p):(∫u,F s u ∂μ)=w s*rectFourier s d*numWave s y:=by
    unfold F
    simp_rw [numWave_split,mul_assoc]
    rw [integral_const_mul,integral_mul_const]
    rfl
  simp_rw [←inner]
  rw [integral_integral_swap fi]
  apply integral_congr_ae
  filter_upwards with u
  exact q.inv _

theorem box_identity (q:KernelLaw n T w K)
    (χ:ScatterSpace p→ℝ) (ψ:ScatterSpace p→NumSpace p) (z:RankPlane p):
    (bandTrial 4 n (boxProfile w χ ψ) z).re =
      χ z.2*(∫u in Icc (-(ψ z.2)) (ψ z.2), K (z.1-u)):=by
  have id:bandTrial 4 n (boxProfile w χ ψ) z =
      (χ z.2:ℂ)*(∫s,w s*rectFourier s (ψ z.2)*numWave s z.1):=by
    unfold bandTrial
    rw [←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    by_cases h:‖s‖≤(n:ℝ)^4
    · rw [if_pos h];simp only [boxProfile,numWave,mul_assoc]
    rw [if_neg h,q.cut s (not_le.mp h).le,zero_mul,zero_mul,mul_zero]
  have eq:(∫u in Icc (-(ψ z.2)) (ψ z.2),(K (z.1-u):ℂ))=
      ((∫u in Icc (-(ψ z.2)) (ψ z.2), K (z.1-u)):ℝ):=integral_ofReal
  rw [id,box_product q,eq,←Complex.ofReal_mul,Complex.ofReal_re]

#print axioms box_identity

end SelfNormalized.TwoRunBounds
end
