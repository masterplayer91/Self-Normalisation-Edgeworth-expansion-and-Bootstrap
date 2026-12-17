import SelfNormalized.Section839TailFouTarget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
set_option maxHeartbeats 4000000
namespace Section811
theorem hermite_exp_moment (z : ℂ) :
    (∫ x, ((x : ℂ) ^ 2 - 1) * Complex.exp (z * x) ∂(gaussianReal 0 1) =
        z ^ 2 * Complex.exp (z ^ 2 / 2)) ∧
      (∫ x, ((x : ℂ) ^ 3 - 3 * x) * Complex.exp (z * x) ∂(gaussianReal 0 1) =
        z ^ 3 * Complex.exp (z ^ 2 / 2)) := by
  have i := fun k (_ : k ≤ 3) => gauss_pow_exp_integrable k z
  have m := fun k (hk : k ≤ 3) => gauss_exp_moment k hk z
  constructor
  · simp_rw [sub_mul, one_mul]
    have i0 := i 0 (by norm_num); simp only [pow_zero, one_mul] at i0
    have m0 := m 0 (by norm_num); simp only [pow_zero, one_mul] at m0
    rw [integral_sub (i 2 (by norm_num)) i0, m 2 (by norm_num), m0]
    simp [gaussP]; ring
  · simp_rw [sub_mul, mul_assoc]
    have i1 := i 1 (by norm_num); simp only [pow_one] at i1
    have m1 := m 1 (by norm_num); simp only [pow_one] at m1
    have i3 := i 3 (by norm_num)
    rw [integral_sub i3 (i1.const_mul 3), integral_const_mul, m 3 (by norm_num), m1]
    simp [gaussP]; ring

theorem he_exp_moment (k : ℕ) (hk : k ≤ 3) (z : ℂ) :
    ∫ x, (he k x : ℂ) * Complex.exp (z * x) ∂(gaussianReal 0 1) = z ^ k * Complex.exp (z ^ 2 / 2) := by
  interval_cases k
  · have := gauss_exp_moment 0 (by norm_num) z; simpa [he, gaussP] using this
  · have := gauss_exp_moment 1 (by norm_num) z; simpa [he, gaussP] using this
  · simpa [he] using (hermite_exp_moment z).1
  · simpa [he] using (hermite_exp_moment z).2

theorem he_exp_integrable (k : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => (he k x : ℂ) * Complex.exp (z * x)) (gaussianReal 0 1) := by
  have i := fun m => gauss_pow_exp_integrable m z
  rcases k with _ | _ | _ | _ | k
  · simpa [he] using i 0
  · simpa [he] using i 1
  · have := (i 2).sub (i 0); refine this.congr (ae_of_all _ fun x => ?_); simp [he]; ring
  · have := (i 3).sub ((i 1).const_mul 3); refine this.congr (ae_of_all _ fun x => ?_)
    simp [he]; ring
  · simp [he]

end Section811
namespace EvenFit
open Section811
variable {k n p:ℕ}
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


end EvenFit
end OrdinaryWildThreeHalves
