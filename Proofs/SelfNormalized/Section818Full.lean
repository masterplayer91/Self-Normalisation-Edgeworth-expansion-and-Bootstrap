import SelfNormalized.Section818Window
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

/-- The adjustment includes the signed Gram term and the Gaussian sieve remainder.
The Gaussian subtraction has exactly the same retained indices as the expansion. -/
def adjustment (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (c:ℝ) (x:Rows n p) (t:ℝ):=
  affineCDF P A c x t-maskCDF (standardArray p) (keepColumns c x) (modulus (correlatedObservation A)) t

/-- Full recomputed wild CDF, with a simultaneous estimate at every admissible
point. In particular no choice of a fitted threshold is used to define E. -/
theorem full_CDF_crossing {η β u γ N:ℝ}
    (h:Parameters ν B η β M κ U u γ) (cp:0<c) (cu:c≤1/8) (nn:1≤N):
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → curve A t ∈ Icc (η/2) (1-η/2) →
      |min s t-s| * (1+|s|) ≤ 1 →
      N * |(wildCDF ν t x-curve A t)-adjustment P A c x t| < FineStrip.boundary s x :=by
  let L:=windowCap κ η
  have ln:0≤L:=zero_le_one.trans (windowCap_one ..)
  have np:=zero_lt_one.trans_le nn
  obtain ⟨C,cp₁,nonlin⟩:=nonlinear_CDF_crossing h cp cu ln (by positivity:0≤3*N)
  obtain ⟨D,dp,tan⟩:=tangent_CDF_crossing h cp cu ln (by linarith:1≤3*N)
  obtain ⟨F,T,fp,_,restore⟩:=uniform_restoration (κ:=κ) h.weights h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt h.freq_pos h.gap_lo h.gap_hi cp cu (by positivity:0<3*N)
  refine ⟨C+D+F,by positivity,?_⟩
  intro n p _ _ P A data fac s cent
  obtain ⟨E,ee,out⟩:=nonlin n p P A data fac s cent
  obtain ⟨E',ee',out'⟩:=tan n p P A data fac s cent
  obtain ⟨E'',ee'',out''⟩:=restore n p P A (Move.design data) (single_gap zero_lt_one data) fac s cent
  rw [rate_squared] at ee''
  refine ⟨(E∪E')∪E'',(measureReal_union_le ..).trans
      ((add_le_add ((measureReal_union_le ..).trans (add_le_add ee ee')) ee'').trans_eq
      (by rw [add_mul,add_mul])),?_⟩
  intro x hx t tp tc near
  obtain ⟨hi,bd,en⟩:=window_bound (n:=n) (Move.design data) fac h.lower h.eta_pos h.eta_lt tc
  have e₁:=out x (fun v=>hx (Or.inl (Or.inl v))) t tp.le near ((le_abs_self _).trans bd)
  have e₂:=out' x (fun v=>hx (Or.inl (Or.inr v))) t tp near hi bd en
  have e₃:3*N* |(actual ν x t-curve A t)-keptGap ν A c x t|<FineStrip.boundary s x:=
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

end OrdinaryWildThreeHalves.EvenFit
