import SelfNormalized.Section827JetPlane
import SelfNormalized.Section826BoxCanonical
import SelfNormalized.Section826GramSmooth
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1800000
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
variable {n p m k:ℕ} {a b H T:ℝ}
    {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {x:Rows n p}
    {χ:ScatterSpace p→ℝ} {ψ:ScatterSpace p→NumSpace p}


def gaussRows (n:ℕ):Measure (Fin n→ℝ):=Measure.pi (fun _:Fin n=>gaussianReal 0 1)

instance probabilityGaussRows (n:ℕ):IsProbabilityMeasure (gaussRows n):=
    Measure.pi.instIsProbabilityMeasure _

def gaussPlane (x:Rows n p) (g:Fin n→ℝ):RankPlane p:=((observedPlane x g).1,0)

theorem gaussPlane_meas (x:Rows n p):Measurable (gaussPlane x):=by
  unfold gaussPlane observedPlane;fun_prop

theorem gauss_pair (x:Rows n p) (g:Fin n→ℝ) (z:RankPlane p):
    planePair z (gaussPlane x g)=∑i,phaseS x z i*g i:=by
  simp only [gaussPlane,planePair,observedPlane,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
    add_zero,phaseS]
  simp_rw [←mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul,←mul_assoc,
    ←Finset.sum_div]
  rw [Finset.sum_comm]

theorem gauss_transform (x:Rows n p) (z:RankPlane p):
    phi (gaussRows n) (fun g=>planePair z (gaussPlane x g))=gaussCF x z:=by
  simp_rw [gauss_pair]
  unfold gaussRows gaussCF
  rw [independent_phases _ (fun i=>fun w=>phaseS x z i*w)]
  apply Finset.prod_congr rfl
  intro i hi
  have eq:phi (gaussianReal 0 1) (fun w=>phaseS x z i*w)=
      charFun (gaussianReal 0 1) (phaseS x z i):=by
    rw [charFun_apply_real]
    apply integral_congr_ae
    exact ae_of_all _ fun g=>by simp [mul_comm]
  rw [eq,charFun_gaussianReal,gaussArm,rowNormal,Complex.ofReal_exp]
  congr 1;push_cast;ring

theorem gaussian_fubini (x:Rows n p) {g:RankPlane p→ℂ} (gi:Integrable g) (gm:Measurable g):
    Integrable (fun w=>synthesis volume g (gaussPlane x w)) (gaussRows n) ∧
    (∫w,synthesis volume g (gaussPlane x w) ∂gaussRows n)=∫z,g z*gaussCF x z:=by
  let F:=fun w z=>g z*Complex.exp ((planePair z (gaussPlane x w):ℂ)*Complex.I)
  have mm:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F
    refine (gm.comp measurable_snd).mul ?_
    unfold planePair gaussPlane observedPlane
    fun_prop
  have i:Integrable (Function.uncurry F) ((gaussRows n).prod volume):=by
    have j:Integrable (fun u:(Fin n→ℝ)×RankPlane p=>‖g u.2‖) ((gaussRows n).prod volume):=by
      simpa only [one_mul] using (integrable_const (μ:=gaussRows n) (1:ℝ)).mul_prod gi.norm
    refine j.mono' mm.aestronglyMeasurable ?_
    filter_upwards with u
    simp [Function.uncurry,F,norm_mul,Complex.norm_exp_ofReal_mul_I]
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  rw [←gauss_transform]
  unfold F phi
  rw [integral_const_mul]

theorem gaussian_trial [NeZero n] (x:Rows n p) {f:RankPlane p→ℂ}
    (hn:0≤H) (hf:SmoothBand m k n H f):
    Integrable (fun g=>(bandTrial m n f (gaussPlane x g)).re) (gaussRows n) ∧
    (∫z,scatterWeight m n f z * gaussCF x z).re=
      ∫g,(bandTrial m n f (gaussPlane x g)).re ∂gaussRows n:=by
  obtain ⟨U,up,h⟩:=spectral_of_smoothBand p zero_lt_one hn m k
  have wt:=h n f hf
  obtain ⟨i,eq⟩:=gaussian_fubini x (weight_int wt) wt.1
  simp_rw [←smoothBand_synthesis hn hf]
  rw [←eq]
  exact ⟨i.re,(integral_re i).symm⟩

#print axioms gaussian_trial

end SelfNormalized.TwoRunBounds
end
