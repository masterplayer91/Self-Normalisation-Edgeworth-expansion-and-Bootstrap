import SelfNormalized.Section817FitL1
import SelfNormalized.Section811Edgeworth

/-! Exact signed Gaussian law with the Gram first variation.
Hermite indices are added before taking products so diagonal terms
produce the centered second polynomial. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open Section811

def fitStd (p : ℕ) : Measure (Vec p) := Measure.pi fun _ => gaussianReal 0 1

instance fitStd_prob (p : ℕ) : IsProbabilityMeasure (fitStd p) := by
  unfold fitStd
  infer_instance

def fitPhase (z : Fin p → ℂ) (w : Vec p) := Complex.exp (∑ i, z i * (w i : ℂ))
def fitCore (z : Fin p → ℂ) := Complex.exp (∑ i, z i^2/2)

structure FitRep (ρ : Vec p → ℝ) (F : (Fin p → ℂ) → ℂ) : Prop where
  meas : Measurable ρ
  intg (z : Fin p → ℂ) : Integrable (fun w => (ρ w : ℂ) * fitPhase z w) (fitStd p)
  transform (z : Fin p → ℂ) :
    (∫ w, (ρ w : ℂ) * fitPhase z w ∂fitStd p) = F z * fitCore z

theorem FitRep.add {f g : Vec p → ℝ} {F G : (Fin p → ℂ) → ℂ}
    (hf : FitRep f F) (hg : FitRep g G) : FitRep (fun w => f w + g w) (fun z => F z + G z) := by
  refine ⟨hf.meas.add hg.meas, fun z => ?_,fun z => ?_⟩
  · simp only [Complex.ofReal_add,add_mul]
    exact (hf.intg z).add (hg.intg z)
  · simp only [Complex.ofReal_add,add_mul,integral_add (hf.intg z) (hg.intg z),
      hf.transform,hg.transform]

theorem FitRep.smul {f : Vec p → ℝ} {F : (Fin p → ℂ) → ℂ} (hf : FitRep f F) (u : ℝ) :
    FitRep (fun w => u * f w) (fun z => (u:ℂ) * F z) := by
  refine ⟨measurable_const.mul hf.meas, fun z => ?_,fun z => ?_⟩
  · simp only [Complex.ofReal_mul,mul_assoc]
    exact (hf.intg z).const_mul _
  · simp only [Complex.ofReal_mul,mul_assoc,integral_const_mul,hf.transform]

theorem FitRep.sum {m : ℕ} {f : Fin m → Vec p → ℝ} {F : Fin m → (Fin p → ℂ) → ℂ}
    (h : ∀ i, FitRep (f i) (F i)) :
    FitRep (fun w => ∑ i, f i w) (fun z => ∑ i, F i z) := by
  refine ⟨Finset.measurable_sum _ (fun i _ => (h i).meas), fun z => ?_,fun z => ?_⟩
  · simp only [Complex.ofReal_sum, sum_mul]
    exact integrable_finset_sum _ fun i _ => (h i).intg z
  · simp only [Complex.ofReal_sum, sum_mul]
    rw [integral_finset_sum _ (fun i _ => (h i).intg z)]
    exact sum_congr rfl fun i _ => (h i).transform z

theorem FitRep.congr {f : Vec p → ℝ} {F G : (Fin p → ℂ) → ℂ}
    (hf : FitRep f F) (eq : ∀ z, F z = G z) : FitRep f G := by
  rwa [←funext eq]

def fitHerm (m : Fin p → ℕ) (w : Vec p) := ∏ i, he (m i) (w i)

theorem fit_herm (m : Fin p → ℕ) (hm : ∀ i, m i ≤ 3) :
    FitRep (fitHerm m) (fun z => ∏ i, z i ^ m i) := by
  have h (z : Fin p → ℂ) (w : Vec p) :
      (fitHerm m w : ℂ) * fitPhase z w =
        ∏ i, (he (m i) (w i) : ℂ) * Complex.exp (z i * w i) := by
    rw [fitHerm, fitPhase, Complex.exp_sum, Complex.ofReal_prod, prod_mul_distrib]
  refine ⟨Finset.measurable_prod _ (fun i _ =>
    (he_measurable _).comp (measurable_pi_apply i)),?_,?_⟩
  all_goals
    intro z
    simp_rw [h]
    let ms : ∀ _ : Fin p, MeasureSpace ℝ := fun _ => ⟨gaussianReal 0 1⟩
    let sf : ∀ i, @SigmaFinite ℝ (ms i).toMeasurableSpace (ms i).volume :=
      fun _ => inferInstanceAs (SigmaFinite (gaussianReal 0 1))
    let f := fun (i : Fin p) (x : ℝ) => (he (m i) x : ℂ) * Complex.exp (z i * x)
  · exact @Integrable.fintype_prod ℂ _ (Fin p) _ ℝ f ⟨gaussianReal 0 1⟩
      (inferInstanceAs (SigmaFinite (gaussianReal 0 1)))
      (fun i => he_exp_integrable (m i) (z i))
  · refine Eq.trans (@integral_fintype_prod_eq_prod ℂ _ (Fin p) _ (fun _ => ℝ) f ms sf) ?_
    have e (i : Fin p) : ∫ x, f i x ∂(gaussianReal 0 1) =
        z i ^ m i * Complex.exp ((z i)^2/2) := he_exp_moment _ (hm i) _
    change (∏ i, ∫ x, f i x ∂(gaussianReal 0 1)) = _
    simp_rw [e,prod_mul_distrib,fitCore,Complex.exp_sum]



def fitIndex (i : Fin p) : Fin p → ℕ := fun j => if j = i then 1 else 0

theorem fit_index (i : Fin p) (z : Fin p → ℂ) :
    (∏ j, z j ^ fitIndex i j) = z i := by
  have h (j : Fin p) : z j ^ fitIndex i j = if j = i then z j else 1 := by
    unfold fitIndex; split_ifs <;> simp
  simp_rw [h]
  simp

theorem fit_unit (p : ℕ) : FitRep (p:=p) (fun _ => 1) (fun _ => 1) := by
  simpa [show fitHerm (p:=p) (fun _ => 0) = fun _ => 1 by funext w; simp [fitHerm,he]] using fit_herm (p:=p) (fun _ => 0) (fun _ => by norm_num)

theorem fit_one (i : Fin p) : FitRep (fitHerm (fitIndex i)) (fun z => z i) := by
  exact (fit_herm _ (fun _ => by unfold fitIndex; split_ifs <;> decide)).congr (fit_index i)

theorem fit_two (i j : Fin p) :
    FitRep (fitHerm (fitIndex i + fitIndex j)) (fun z => z i*z j) := by
  apply (fit_herm _ (fun _ => by
    simp only [Pi.add_apply,fitIndex]; split_ifs <;> decide)).congr
  intro z
  simp only [Pi.add_apply, pow_add, prod_mul_distrib,fit_index]

def fitLinear (u : Vec p) (w : Vec p) := ∑ i,u i * fitHerm (fitIndex i) w
def fitQuadratic (u v : Vec p) (w : Vec p) :=
  ∑ i, ∑ j,u i*v j * fitHerm (fitIndex i + fitIndex j) w
def fitEval (u : Vec p) (z : Fin p → ℂ) := ∑ i,(u i:ℂ)*z i

theorem fit_linear (u : Vec p) : FitRep (fitLinear u) (fitEval u) :=
  FitRep.sum (fun i => (fit_one i).smul (u i))

theorem fit_quadratic (u v : Vec p) :
    FitRep (fitQuadratic u v) (fun z => fitEval u z * fitEval v z) := by
  apply (FitRep.sum (fun i => FitRep.sum
    (fun j => (fit_two i j).smul (u i*v j)))).congr
  intro z
  unfold fitEval
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  push_cast;ring

def fitSigned (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) (w : Vec p) :=
  1 + ((∑ j,∑ l,Δ j l/2 * fitQuadratic (D j) (D l) w) +
      ∑ j,(-t*Δ j j/2) * fitLinear (D j) w)

theorem fit_signed (D : Fin k → Vec p) (Δ : Table k) (t : ℝ) :
    FitRep (fitSigned D Δ t) (fun z => 1 + quad (fun j => fitEval (D j) z) t Δ) := by
  apply ((fit_unit p).add ((FitRep.sum (fun j => FitRep.sum (fun l =>
    (fit_quadratic (D j) (D l)).smul (Δ j l/2)))).add (FitRep.sum
      (fun j => (fit_linear (D j)).smul (-t*Δ j j/2))))).congr
  intro z
  unfold quad
  simp only [sum_div,sub_eq_add_neg,←sum_neg_distrib]
  congr 1
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro l _
    push_cast;ring
  · apply sum_congr rfl
    intro j _
    push_cast;ring


def fitFactor (A : Fin k → Vec p) (w : Vec p) : Vec k := fun j => ∑ i, A j i*w i
def fitPull (A : Fin k → Vec p) (a : Fin k → ℂ) : Fin p → ℂ := fun i => ∑ j, a j*A j i

theorem fit_phase_eq (A : Fin k → Vec p) (a : Fin k → ℂ) (w : Vec p) :
    Complex.exp (∑ j,a j*(fitFactor A w j : ℂ)) = fitPhase (fitPull A a) w := by
  simp only [fitPhase,fitPull,fitFactor,Complex.ofReal_sum,Complex.ofReal_mul,mul_sum,sum_mul,
    mul_assoc]
  rw [sum_comm]

theorem fit_pull_eval (D A : Fin k → Vec p)
    (dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0) (a : Fin k → ℂ) (j : Fin k) :
    fitEval (D j) (fitPull A a) = a j := by
  unfold fitEval fitPull
  simp only [mul_sum]
  rw [sum_comm]
  have h (l : Fin k) : (∑ i,(D j i : ℂ)*(a l * A l i)) =
      a l * ((∑ i,D j i*A l i:ℝ):ℂ) := by
    rw [Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    push_cast;ring
  simp [h,dual,apply_ite Complex.ofReal,ite_mul,mul_ite]

theorem fit_pull_core (A : Fin k → Vec p) (R : Table k)
    (fac : ∀ j l, (∑ i,A j i*A l i) = R j l) (a : Fin k → ℂ) :
    fitCore (fitPull A a) = Complex.exp ((∑ j,∑ l,a j*a l*(R j l:ℂ))/2) := by
  unfold fitCore fitPull
  rw [←sum_div]
  congr 2
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  rw [←fac,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast;ring

theorem fit_signed_response (D A : Fin k → Vec p) (R : Table k)
    (diag : ∀ j, R j j = 1) (fac : ∀ j l,(∑ i,A j i*A l i) = R j l)
    (dual : ∀ j l, (∑ i,D j i*A l i) = if j = l then 1 else 0)
    (a : Fin k → ℂ) (t : ℝ) (J : Fin k → Fin p) (x : Rows n p) :
    (∫ w, (fitSigned D (raw J x-R) t w:ℂ) * Complex.exp (∑ j,a j*(fitFactor A w j : ℂ))
      ∂fitStd p) = response a t R J x := by
  simp_rw [fit_phase_eq]
  rw [(fit_signed D _ t).transform,fit_pull_core A _ fac,response,gaussian_eq _ _ _ diag]
  simp_rw [fit_pull_eval D A dual,mul_comm]

theorem FitRep.base {ρ : Vec p → ℝ} {F : (Fin p → ℂ) → ℂ}
    (h : FitRep ρ F) : Integrable ρ (fitStd p) := by
  simpa [fitPhase] using (h.intg 0).re

theorem FitRep.factor_intg {ρ : Vec p → ℝ} {F : (Fin p → ℂ) → ℂ}
    (h : FitRep ρ F) (A : Fin k → Vec p) (a : Vec k) :
    Integrable (fun w => |ρ w| * ∏ j,Real.exp (a j * fitFactor A w j)) (fitStd p) := by
  refine (h.intg (fitPull A (fun j => (a j:ℂ)))).norm.congr ?_
  filter_upwards with w
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,←fit_phase_eq, Complex.norm_exp,
    Complex.re_sum, ←Real.exp_sum]
  simp [Complex.mul_re]

theorem fit_dual (A : Fin k → Vec p) (R H : Matrix (Fin k) (Fin k) ℝ)
    (fac : ∀ j l, (∑ i,A j i*A l i) = R j l) (inv : H*R = 1) :
    ∀ j l, (∑ i,(∑ m,H j m*A m i)*A l i) = if j = l then 1 else 0 := by
  intro j l
  simp only [sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [←mul_sum,fac,←Matrix.mul_apply,inv,Matrix.one_apply]

end OrdinaryWildThreeHalves.EvenFit
end
