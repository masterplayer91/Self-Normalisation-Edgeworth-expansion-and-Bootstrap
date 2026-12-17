import SelfNormalized.Section818DirectResult
import SelfNormalized.Section818Mean
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)

/-- Local expansion of the full conditional distribution, uniform in the
central interval. The explicit width has an O(D³/n) mean. -/
theorem conditional_gram_expansion {η β u γ:ℝ} (h:Parameters ν B η β M κ U u γ)
    (cp:0<c) (cu:c≤1/8):
    ∃ K d Z z V Y J:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧ 0≤Z ∧ 0≤z ∧ 0≤Y ∧ 0≤J ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    let W:=quadraticWidth (n:=n) P A c s Z z V Y J
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    Charge (sample P n) W (K * (logSize n p^3/n)) ∧
    ∀ x ∉ E, ∀ t : ℝ, |curve A t-curve A s|≤d →
      0<t ∧ |wildCDF ν t x-gramRank P A c x t| ≤ W x :=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  let L:=windowCap κ η
  have ln:0≤L:=zero_le_one.trans (windowCap_one ..)
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨C,z,V,Y,c₁,zn,yn,tan⟩:=tangent_width h cp cu ln
  obtain ⟨F,J,fp,jp,restore⟩:=uniform_restoration (κ:=κ) h.weights h.moment up ep h.eta_lt
    h.freq_pos h.gap_lo h.gap_hi cp cu zero_lt_one
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn:0≤B:=by
    obtain ⟨v,hv⟩:=w.2.1.exists
    exact (abs_nonneg _).trans hv
  obtain ⟨a,ap,gap⟩:=gap_of_density w.1
  have cu':c≤1:=by linarith
  obtain ⟨Q,qp,pr⟩:=good_mid (κ:=κ) (K:=U) h.moment cp cu'
  let Z:=(1+scalarPrice Q L)*(1*(2*pen (colBound Q c) B L a))
  let Y':=Y+sumBudget U (η/2) (exp 1)
  have Yn:0≤Y':=by unfold Y' sumBudget;positivity
  have Zn:0≤Z:=by
    have :=scalarPrice_nn Q L
    have :=pen_nonneg (colBound Q c) B L ap
    unfold Z; positivity
  obtain ⟨R,rp,m⟩:=quadratic_mean h cp cu Zn zn V Yn jp.le
  refine ⟨C+F+6+R,d,Z,z,V,Y',J,by positivity,dp,du,Zn,zn,Yn,jp.le,?_⟩
  intro n p _ _ P A data fac s cent W
  have rn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
  have charge:Charge (sample P n) W ((C+F+6+R)*(logSize n p^3/n)):=by
    have q:=m n p P A data fac s cent
    exact ⟨q.meas,q.nn,q.int,q.est.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) rn)⟩
  by_cases ru:rate n p≤1
  · have data':=Move.design data
    obtain ⟨E,ee,out⟩:=tan n p P A data fac s cent
    obtain ⟨E',ee',out'⟩:=restore n p P A data' (single_gap zero_lt_one data) fac s cent
    let G:={x:Rows n p|¬GoodMid P c Q x}
    have gg:=pr n p P data' ru
    rw [rate_squared] at ee' gg
    refine ⟨(E∪E')∪G,(measureReal_union_le ..).trans ((add_le_add
      ((measureReal_union_le ..).trans (add_le_add ee ee')) gg).trans
      (by rw [←add_mul,←add_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right rp.le) rn)),charge,?_⟩
    intro x hx t ht
    obtain ⟨ct,tp,near⟩:=loc p P A data' fac s cent t ht
    have g:GoodMid P c Q x:=by by_contra bad;exact hx (Or.inr bad)
    obtain ⟨hi,bd,en⟩:=window_bound (n:=n) data' fac h.lower ep h.eta_lt ct
    have e₁:=nonlinear_bound data' fac wt gap ap bn cp cu' qp ln zero_le_one g ru
      (radius_nonneg A ep cent) tp.le near ((le_abs_self _).trans bd)
    rw [one_mul] at e₁
    have e₂:=out x (fun v=>hx (Or.inl (Or.inl v))) t tp near hi bd en
    have e₃:|(actual ν x t-curve A t)-keptGap ν A c x t|≤J*(fraction c x+rate n p^2):=
      (out' x (fun v=>hx (Or.inl (Or.inr v))) t ct).1
    rw [actual_id,keptGap,retained_id x ν c tp.le] at e₃
    obtain ⟨e,small,eq⟩:=masked_response data' A fac up (half_pos ep) ru tp.le ct (keepColumns c x)
    have e₄:=eq c x rfl
    unfold maskedLaw at e₄
    refine ⟨tp,?_⟩
    unfold gramRank
    change |wildCDF ν t x-(curve A t+_)|≤ allWidth n P A s Z 1 x +
      (allWidth n P A s z V x + (Y+sumBudget U (η/2) (exp 1))*rate n p^2) + J*(fraction c x+rate n p^2)
    change |wildCDF ν t (screen c x)-tangentCDF ν c x t| ≤ allWidth n P A s Z 1 x at e₁
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp e₁).1,(abs_le.mp e₂).1,(abs_le.mp e₃).1,e₄,(abs_le.mp small).1]
    · linarith only [(abs_le.mp e₁).2,(abs_le.mp e₂).2,(abs_le.mp e₃).2,e₄,(abs_le.mp small).2]
  · refine ⟨Set.univ,measureReal_le_one.trans ?_,charge,fun x hx=>False.elim (hx trivial)⟩
    rw [←rate_squared]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_of_not_ge ru))

end OrdinaryWildThreeHalves.EvenFit
