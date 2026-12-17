import HD44.TrialPolyScatter
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

def realizes (Y : Rows n p) (x : Arr p) (I : Finset (Fin p)) (D : Rows n p) : Prop :=
  ∀ i ∈ I,∀ j ∈ I,gram D i j = scatterAt Y x i j

def repr (Y : Rows n p) (x : Arr p) (I : Finset (Fin p)) : Rows n p :=
  if h : ∃ D, realizes Y x I D then h.choose else 0

/-- Only selected minors are realized. No full-rank extension of the
entire fitted Gram matrix in the ambient coordinates is needed. -/
def rank (Y : Rows n p) (x : Arr p) (s : ℝ) :=
  partialSum (fun I => hits (repr Y x I) s I) univ (order n p)

theorem rank_gram {x : Arr p} (eq : scatterAt Y x = gram D) :
    rank Y x = cdfAt n D := by
  funext s
  have e : (fun I => hits (repr Y x I) s I) = hits D s := by
    funext I
    apply hits_minor
    have h : ∃ E, realizes Y x I E := ⟨D,by unfold realizes; rw [eq];intros;rfl⟩
    rw [repr,dif_pos h]
    intro i hi j hj
    exact (h.choose_spec i hi j hj).trans (by rw [eq])
  rw [rank,e];rfl

def crossing (Y : Rows n p) (x : Arr p) (q t : ℝ) :=
  sInf {s : ℝ | ∃ r : ℚ, s = r ∧ q < (r:ℝ) ∧ t < rank Y x r}

def chart (Y : Rows n p) (q t : ℝ) : Score p :=
  fun j x => crossing Y x q t * √(scatterAt Y x j j) / √(n:ℝ)

theorem chart_gram {x : Arr p} (eq : scatterAt Y x = gram D) (q t : ℝ) (j : Fin p) :
    chart Y q t j x = boundAt D q t j := by
  rw [chart,crossing,rank_gram eq,eq,boundAt,norm_gram]
  rfl

theorem chart_center (Y : Rows n p) (q t : ℝ) (j : Fin p) :
    chart Y q t j 0 = boundAt (trim Y) q t j := by
  apply chart_gram
  funext i l
  simp [scatterAt]

theorem chart_curve (Y : Rows n p) (ξ : Vec n) (q t : ℝ) (j : Fin p)
    {v : ℝ} (hv : v ∈ unitSeg) :
    chart Y q t j (v • direction Y ξ) = boundAt (interpolate Y ξ v) q t j := by
  apply chart_gram
  funext i l
  rw [scatter_direction,interpolate_gram Y ξ hv]

theorem chart_end (Y : Rows n p) (ξ : Vec n) (q t : ℝ) (j : Fin p) :
    chart Y q t j (direction Y ξ) = boundAt (weighted (trim Y) ξ) q t j :=
  chart_gram (scatter_endpoint Y ξ) q t j

theorem close_curve (reg : Correction.Regular P M Y) (hw : ∀ i, |ξ i| ≤ 4)
    (hz : calm Y M 4 ξ) {v : ℝ} (hv : v ∈ unitSeg) :
    closeGram P M 4 (interpolate Y ξ v) := by
  intro j k
  have h := close_trimmed reg.rs reg.reg reg.mn (by norm_num : (1:ℝ) ≤ 4) j k
  have g := close_weighted reg.rs reg.reg hw hz j k
  have dp := zero_le_one.trans (size_lb (n:=n) (p:=p))
  rw [interpolate_gram Y ξ hv,
    show ((1-v)*gram (trim Y) j k+v*gram (weighted (trim Y) ξ) j k)/n-correl P j k =
      (1-v)*(gram (trim Y) j k/n-correl P j k) +
      v*(gram (weighted (trim Y) ξ) j k/n-correl P j k) by ring]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) dp).trans ?_
  rw [abs_mul,abs_mul v,abs_of_nonneg (sub_nonneg.mpr hv.2),abs_of_nonneg hv.1]
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hv.2),mul_le_mul_of_nonneg_left g hv.1]

end HD44.Six.Counts.SparseRank.TrialPoly
