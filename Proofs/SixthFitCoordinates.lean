import CoordinateSixthDeviation
import SixthFittedPrice
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments EmpiricalOrdinary EmpiricalEndpoint OrdinaryCLT EmpiricalTube TrueBoundedComponent
/-- Domain for the two nested changes of coordinates, with the physical row
bound retained for the next (centered, scaled, discrete) population. -/
def fitDomain {p n : ℕ} (D:ℝ) (x:Rows n p) : Prop :=
   regularCoordinates x ∧ ∀i, ‖x i‖≤D*sqrt n

theorem bounded_sixth_fit {p : ℕ} [NeZero p] {D:ℝ} (dp:0<D) :
    ∃ C : ℝ, 0<C ∧ ∀ (n : ℕ) [NeZero n] (P : RowLaw p) {M:ℝ}, 0≤M →
      standardRows P → momentBound P 6 M → (∀ᵐ y ∂(P:Measure (Vec p)), ‖y‖≤D*sqrt n) →
      (Measure.pi (fun _ : Fin n=>(P:Measure (Vec p)))).real {x:Rows n p | ¬fitDomain D x}
        ≤ C*(1+M)/(n:ℝ)^2 := by
  let δ:ℝ:=1/8
  have ep:0<δ:=by norm_num [δ]
  let c:=20+D^2
  have cp:0<c:=by dsimp [c];positivity
  refine ⟨(p:ℝ)*c/δ^4,by have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
                         positivity,?_⟩
  intro n _ P M mp std mom bound
  let μ:=(P:Measure (Vec p))
  let Q:=Measure.pi (fun _:Fin n=>μ)
  haveI:IsProbabilityMeasure μ:=P.2
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  let e := fun (j:Fin p) => {x:Rows n p|δ≤|ravg (fun y:Vec p=>y j) x|} ∪
    {x:Rows n p|δ≤|ravg (fun y:Vec p=>y j^2-1) x|}
  have each (j:Fin p): Q.real (e j) ≤ c*(1+M)/(δ^4*(n:ℝ)^2):=by
    have v:(∫ y:Vec p,y j^2 ∂μ)=1:=by simpa only [pow_two,correl] using (std j).2
    have m:(∫ y:Vec p,y j^6 ∂μ)≤M:=by
      have eq(x:Vec p):|x j|^(6:ℝ)=x j^6:=by rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast,Even.pow_abs (by decide:Even 6)]
      simpa only [eq] using (mom j).2
    obtain ⟨a,b⟩:=coordinate_sixth_deviation μ n (fun y:Vec p=>y j) (measurable_pi_apply j) dp mp ep
      (bound.mono fun y hy=>(abs_coord y j).trans hy) (std j).1 v m
    apply (measureReal_union_le ..).trans ((add_le_add a b).trans ?_)
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp only [c];nlinarith only [mp,sq_nonneg D]
  have outside (x:Rows n p) (hx:x∉⋃j,e j):regularCoordinates x:=by
    let h:=(sqrt (n:ℝ))⁻¹
    have hs:h^2=(n:ℝ)⁻¹:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le]
    have nh:(n:ℝ)*h^2=1:=by rw [hs,mul_inv_cancel₀ np.ne']
    have g(j:Fin p):x∉e j:=fun he=>hx (mem_iUnion.mpr ⟨j,he⟩)
    have means(j):|rawMean h x j|≤δ:=by
      have notBig : ¬δ≤|ravg (fun y:Vec p=>y j) x|:=fun z=>g j (Or.inl z)
      simpa only [rawMean,ravg,hs] using (le_of_lt (lt_of_not_ge notBig))
    have absCov(j):|rawSecond h x j j-1|≤δ:=by
      have notBig : ¬δ≤|ravg (fun y:Vec p=>y j^2-1) x|:=fun z=>g j (Or.inr z)
      have eq:ravg (fun y:Vec p=>y j^2-1) x=rawSecond h x j j-1:=by
        simp only [ravg,rawSecond,hs,pow_two,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,mul_sub,inv_mul_cancel₀ np.ne']
      rw [←eq];exact (le_of_lt (lt_of_not_ge notBig))
    have var(j):1/4 ≤ inSample x j j ∧ inSample x j j≤4:=by
      rw [inSample_raw h nh]
      have a:=abs_le.mp (absCov j);have b:=pow_le_pow_left₀ (abs_nonneg _) (means j) 2
      rw [sq_abs] at b;dsimp only [δ] at a b
      constructor <;>nlinarith only [a.1,a.2,b,sq_nonneg (rawMean h x j)]
    constructor
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).2;intro j
      have eq:‖fittedMean x j‖=|rawMean h x j|:=by dsimp only [fittedMean,rawMean];simp only [hs,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,Real.norm_eq_abs]
      rw [eq];exact (means j).trans (by norm_num [δ])
    · intro j
      have lo:=sqrt_le_sqrt (var j).1;have hi:=sqrt_le_sqrt (var j).2
      rw [show sqrt (1/4:ℝ)=1/2 by rw [show (1/4:ℝ)=(1/2)^2 by norm_num,sqrt_sq (by norm_num)]] at lo
      rw [show sqrt (4:ℝ)=2 by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,sqrt_sq (by norm_num)]] at hi
      have sp:0<sqrt (inSample x j j):=by linarith
      dsimp only [varianceScale];rw [inv_eq_one_div,le_div_iff₀ sp,div_le_iff₀ sp];constructor <;>linarith
  have support:∀ᵐ x ∂Q,∀i,‖x i‖≤D*sqrt n:=ae_all_iff.mpr (fun i=>(projection_preserves μ i).quasiMeasurePreserving.ae bound)
  have incl:{x:Rows n p|¬fitDomain D x}≤ᵐ[Q]⋃j,e j := by
    filter_upwards [support] with x hx
    change (¬fitDomain D x) → x∈⋃j,e j
    intro bad;by_cases hn : x∈⋃j,e j
    · exact hn
    · exact (bad ⟨outside x hn,hx⟩).elim
  exact (ENNReal.toReal_mono (measure_ne_top Q _) (measure_mono_ae incl)).trans ((measureReal_iUnion_fintype_le _).trans
    ((sum_le_sum (s:=univ) (fun j _=>each j)).trans_eq (by simp [mul_div_assoc];ring)))

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.bounded_sixth_fit
