import SignedDerivativeOrthants
import LowerOrthantOrientation
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer Specification Experiments FixedDimension RowCoefficient
open ProjectedSandwich (event factorLaw)
theorem lower_signed_edgeworth (k:ℕ)(hk:0<k)(T:ℝ){B M b ρ κ K:ℝ}
    (Bp:0≤B)(mp:0≤M)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(κp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ],
    ∀(X:Ω→V k)(xm:Measurable X)(r:Ω→ℝ)(A:Matrix (Fin k) (Fin k) ℝ){β:ℝ},
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=(n:ℝ)^(11+5*(k:ℝ))
    Measurable r→(n:ℝ)⁻¹≤β→
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    (∀j,∫x,X x j ∂μ=0)→(∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)→
    (∀i,(A*A.transpose) i i=1)→
    (∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v)→
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad X t)‖≤ρ)→
    ∀(s:Fin k→Bool)(t:V k),(∑j,t j)≤T→
    |(transformedLaw (n:=n) μ X).real (lowerEvent s t)-
      ((factorLaw A).real (lowerEvent s t)+(sqrt (n:ℝ))⁻¹*(∑i,∑j,∑l,(∫x,X x i*X x j*X x l ∂μ)*GrowingGaussian.ddWord (GrowingGaussian.factorBox A (fun j=>Iic (t j))) [i,j,l] 0)/6)|≤C*β:=by
  obtain ⟨C,cp,base⟩:=native_derivative_orthants k hk T Bp mp bp r0 r1 κp Kp
  refine ⟨C,cp,?_⟩;filter_upwards [base] with n run
  intro Ω _ μ _ X xm r A β h L rm bb bd xb m2 m4 xc cov diag spec ann s t corner
  have mat:(-A)*(-A).transpose=A*A.transpose:=by simp
  have center(j:Fin k):(∫x,(-X x) j ∂μ)=0:=by simp [xc,integral_neg]
  have cov'(i j:Fin k):(∫x,(-X x) i*(-X x) j ∂μ)=((-A)*(-A).transpose) i j:=by simpa [mat] using cov i j
  have gap(u:V k)(b1:b≤‖u‖)(b2:‖u‖≤L):‖phi μ (linLoad (fun x=> -X x) u)‖≤ρ:=by
    have eq:linLoad (fun x=> -X x) u=linLoad X (-u):=by funext x;simp [linLoad]
    rw [eq];exact ann (-u) (by simpa using b1) (by simpa using b2)
  have cr: -T≤∑j,(-t) j:=by simpa using neg_le_neg corner
  have v:= run μ (fun x=> -X x) xm.neg r (-A) rm bb bd
    (fun x=>by simpa using xb x) m2 m4 center cov' (by simpa only [mat] using diag)
    (by simpa only [mat] using spec) gap s (-t) cr
  rw [sample_reflect μ X xm s t,reference_reflect A s t] at v
  have tr(i j l:Fin k):(∫x,(-X x) i*(-X x) j*(-X x) l ∂μ) = -(∫x,X x i*X x j*X x l ∂μ):=by
    simp [integral_neg]
  simpa only [tr,reference_word_reflect,List.length_cons,List.length_nil,zero_add,
    show (-1:ℝ)^3= -1 by norm_num,neg_one_mul,neg_mul_neg] using v
#print axioms lower_signed_edgeworth
end SelfNormalized.EmpiricalCube
