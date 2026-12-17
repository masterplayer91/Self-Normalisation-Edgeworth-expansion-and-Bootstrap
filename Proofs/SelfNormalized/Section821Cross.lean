import SelfNormalized.Section821Window
import SelfNormalized.Section821Nonlinear
import SelfNormalized.Section821Select
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
theorem full_CDF_crossing {η β u γ N:ℝ}
    (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (nn:1≤N) (gn₀:0≤G):
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → curve A t ∈ Icc (η/2) (1-η/2) →
      |min s t-s| * (1+|s|) ≤ 1 →
      N * |(wildCDF ν t x-curve A t)-adjustment P A c x t| < edge P D₀ a₀ s x :=by
  let L:=windowCap κ η
  have ln:0≤L:=zero_le_one.trans (windowCap_one ..)
  have np:=zero_lt_one.trans_le nn
  obtain ⟨C,cp₁,nonlin⟩:=nonlinear_CDF_crossing h cp cu ln (by positivity:0≤3*N) gn₀
  obtain ⟨D,dp,tan⟩:=tangent_CDF_crossing h cp cu ln (by linarith:1≤3*N) gn₀
  obtain ⟨F,T,fp,_,restore⟩:=uniform_restoration (κ:=κ) h.weights h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt h.freq_pos h.gap_lo h.gap_hi cp cu (by positivity:0<3*N) gn₀
  refine ⟨C+D+F,by positivity,?_⟩
  intro n p _ _ P A data fac s cent D₀ a₀ size₀
  obtain ⟨E,ee,out⟩:=nonlin n p P A data fac s cent D₀ a₀ size₀
  obtain ⟨E',ee',out'⟩:=tan n p P A data fac s cent D₀ a₀ size₀
  obtain ⟨E'',ee'',out''⟩:=restore n p P A (Move.design data) (single_gap zero_lt_one data) fac s cent D₀ a₀ size₀
  rw [rate_squared] at ee''
  refine ⟨(E∪E')∪E'',(measureReal_union_le ..).trans
      ((add_le_add ((measureReal_union_le ..).trans (add_le_add ee ee')) ee'').trans_eq
      (by rw [add_mul,add_mul])),?_⟩
  intro x hx t tp tc near
  obtain ⟨hi,bd,en⟩:=window_bound (n:=n) (Move.design data) fac h.lower h.eta_pos h.eta_lt tc
  have e₁:=out x (fun v=>hx (Or.inl (Or.inl v))) t tp.le near ((le_abs_self _).trans bd)
  have e₂:=out' x (fun v=>hx (Or.inl (Or.inr v))) t tp near hi bd en
  have e₃:3*N* |(actual ν x t-curve A t)-keptGap ν A c x t|<edge P D₀ a₀ s x:=
    (out'' x (fun v=>hx (Or.inr v)) t tc).2
  rw [actual_id,keptGap,retained_id x ν c tp.le] at e₃
  let Z:=maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t
  have tri : |(wildCDF ν t x-curve A t)-adjustment P A c x t| ≤
      |(wildCDF ν t x-curve A t)-(wildCDF ν t (screen c x)-Z)|+
      (|wildCDF ν t (screen c x)-tangentCDF ν c x t| + |tangentCDF ν c x t-affineCDF P A c x t|):=by
    refine (abs_sub_le _ (wildCDF ν t (screen c x)-Z) _).trans (add_le_add le_rfl ?_)
    change |(_-Z)-(_-Z)|≤_
    rw [sub_sub_sub_cancel_right]
    exact abs_sub_le ..
  have tr:=mul_le_mul_of_nonneg_left tri np.le
  unfold Z at tr
  linarith only [tr,e₁,e₂,e₃]



open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve wildCDF)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open Scatter
open SelfNormalized.WildCube (reference_level curve_mono wildCDF_mono fitted signedError)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.WildCube.Observed.Calibration (Active calibration inactive_cdf)
theorem gram_rank_crossing {η β u γ N:ℝ}
    (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (nn:1≤N) (gn₀:0≤G):
    ∃ K d : ℝ, 0 < K ∧ 0 < d ∧ d≤η/2 ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, |curve A t-curve A s|≤d →
      0<t ∧ N * |wildCDF ν t x-gramRank P A c x t| < edge P D₀ a₀ s x :=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  have np:=zero_lt_one.trans_le nn
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨C,c₁,main⟩:=full_CDF_crossing h cp cu (by linarith:1≤2*N) gn₀
  let J:=2*N*sumBudget U (η/2) (exp 1)
  have jn:0≤J:=by unfold J sumBudget;positivity
  obtain ⟨D,d₁,bd⟩:=lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment up ep h.eta_lt cp cu jn gn₀
  refine ⟨C+D+1,d,by positivity,dp,du,?_⟩
  intro n p _ _ P A data fac s cent D₀ a₀ size₀
  by_cases ru:rate n p≤1
  · obtain ⟨E,ee,out⟩:=main n p P A data fac s cent D₀ a₀ size₀
    let F:={x:Rows n p|edge P D₀ a₀ s x≤J*(fraction c x+rate n p^2)}
    have ff:(sample P n).real F≤D*(logSize n p^3/n):=by
      rw [←rate_squared]
      exact bd n p P A (Move.design data) (single_gap zero_lt_one data) fac s cent D₀ a₀ size₀
    have rn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
    refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans
      (by rw [←add_mul];exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) rn)),?_⟩
    intro x hx t ht
    obtain ⟨ct,tp,near⟩:=loc p P A (Move.design data) fac s cent t ht
    have e₁:=out x (fun z=>hx (Or.inl z)) t tp ct near
    have free:J*(fraction c x+rate n p^2)<edge P D₀ a₀ s x:=lt_of_not_ge (fun z=>hx (Or.inr z))
    have fr:0≤fraction c x:=by unfold fraction;positivity
    obtain ⟨e,small,id⟩:=masked_response (Move.design data) A fac up (half_pos ep) ru tp.le ct (keepColumns c x)
    have f:adjustment P A c x t=contraction (priceTable n P A (keepColumns c x) t) (gramDiff P x)+e:=
      id c x rfl
    rw [f] at e₁
    have e₂:2*N* |e|<edge P D₀ a₀ s x:=by
      refine (mul_le_mul_of_nonneg_left small (by positivity:0≤2*N)).trans_lt ?_
      have w:=(mul_le_mul_of_nonneg_left (le_add_of_nonneg_left fr:rate n p^2≤_) jn).trans_lt free
      convert w using 1;unfold J;ring
    refine ⟨tp,?_⟩
    have e₃:=mul_le_mul_of_nonneg_left (abs_add_le
      ((wildCDF ν t x-curve A t)-(contraction (priceTable n P A (keepColumns c x) t) (gramDiff P x)+e)) e) np.le
    rw [show ∀a b c d:ℝ, (a-b)-(c+d)+d=a-(b+c) by intros;ring] at e₃
    unfold gramRank
    linarith only [e₁,e₂,e₃]
  · refine ⟨Set.univ,measureReal_le_one.trans ?_,fun x hx=>False.elim (hx trivial)⟩
    rw [←rate_squared]
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (le_of_not_ge ru))



open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
open Scatter
theorem fixed_rank_crossing {N:ℝ} (h:Parameters ν B η β M κ U u γ) (nn:1≤N) (gn₀:0≤G):
    ∃K d:ℝ,0<K ∧ 0<d ∧ d≤η/2 ∧
    ∀ (n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀i j,(∑b,A i b*A j b)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ,curve A s∈Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃ E:Set (Rows n p), (sample P n).real E ≤ K*(logSize n p^3/n) ∧
    ∀ x∉E, ∀t:ℝ, |curve A t-curve A s|≤d →
      0<t ∧ N * |wildCDF ν t x-fixedRank P A x t| < edge P D₀ a₀ s x:=by
  have up:=h.lower.trans_le h.ordered
  have ep:=h.eta_pos
  let c:ℝ:=1/8
  have cp:0<c:=by unfold c;norm_num
  have np:0≤N:=zero_le_one.trans nn
  obtain ⟨d,dp,du,loc⟩:=local_interval up ep h.eta_lt
  obtain ⟨K,δ,kp,δp,_,cr⟩:=gram_rank_crossing h cp (le_refl c) (by linarith:1≤2*N) gn₀
  obtain ⟨F,fp,sel⟩:=selection_cross h cp (le_refl c) (by positivity:0≤2*N) (windowCap κ η) gn₀
  refine ⟨K+F,min d δ,by positivity,lt_min dp δp,(min_le_left ..).trans du,?_⟩
  intro n p _ _ P A data fac s cent D₀ a₀ size₀
  obtain ⟨E,ee,out⟩:=cr n p P A data fac s cent D₀ a₀ size₀
  have e:=sel n p P A data fac s cent D₀ a₀ size₀
  rw [add_mul]
  refine ⟨E∪_,(measureReal_union_le ..).trans (add_le_add ee e),?_⟩
  intro x hx t ht
  have data':=Move.design data
  obtain ⟨ct,tp,near⟩:=loc p P A data' fac s cent t (ht.trans (min_le_left ..))
  have f:= (out x (fun z=>hx (Or.inl z)) t (ht.trans (min_le_right ..))).2
  have b:=(window_bound (n:=n) data' fac h.lower ep h.eta_lt ct).2.1
  have v:=remove_selection data' h.lower up A fac x b near c
  have g:2*N*|gramRank P A c x t-fixedRank P A x t|<edge P D₀ a₀ s x:=
    (mul_le_mul_of_nonneg_left v (by positivity)).trans_lt (not_le.mp (fun z=>hx (Or.inr z)))
  refine ⟨tp,?_⟩
  linarith only [f,g,mul_le_mul_of_nonneg_left
    (abs_sub_le (wildCDF ν t x) (gramRank P A c x t) (fixedRank P A x t)) np]


end OrdinaryWildThreeHalves.EvenFit.Moving
