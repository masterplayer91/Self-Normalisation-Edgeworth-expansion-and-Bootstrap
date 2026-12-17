import HD44.FaceJets
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open GaussianPair
theorem small_for_jet (mn : 0 ≤ M) (hp : 0 < H) (de : H*δ ≤ 1/4)
    (rt : goalRate n p < exp (-(slack M / √(1/(4096*H))))^4) :
    H*δ+1024*H*widthGram n p M 4 ^ 2 ≤ 1/2 := by
  have cp : 0 < √(1/(4096*H)) := by positivity
  have h : 0 ≤ widthGram n p M 4 := by
    have ll := log_pos (n:=n) (p:=p)
    have zm := le_of_lt (show (0:ℝ) < 4+2*M by linarith)
    have z := eps_pos (n:=n) (p:=p)
    have l : 0 ≤ logInv n p := by
      have f : 0 < slack M := by unfold slack;positivity
      have e : exp (-(slack M / √(1/(4096*H)))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos f cp).le)
      exact (ll (rt.trans_le (pow_le_one₀ (exp_pos _).le e))).le
    unfold widthGram; positivity
  have u := pow_le_pow_left₀ h (width_small mn cp rt) 2
  rw [Real.sq_sqrt (by positivity),le_div_iff₀ (by positivity : 0 < 4096*H)] at u
  linarith only [de,u]

/-- Conditional reduction for the two-run wild rule. The nontrivial
outstanding premise is JetCore, which must be proved for the row laws. -/
theorem theorem44_of_jets {τ : ℝ} (cst : Constants η J A L δ)
    (price : Prices η M J (locationCost η K) A δ) (l : 1 ≤ L)
    (eu : η < 1/2) (mn : 0 ≤ M) (cn : 0 ≤ C) (bn : 0 ≤ B) (kn : 0 ≤ κ) (kp : 0 < K)
    (bound : 5*√(8*B) ≤ J) (mc : L^2/2*δ ≤ 1/2)
    (m : motion η (locationCost η K) J A L ≤ L^2/2)
    (hp : 0 < H) (de : H*δ ≤ 1/4) (large : H+4*H*slotC M ≤ L^2/2)
    (tp : 0 < τ) (core : JetCore η M κ K b ρ C B J A L δ H τ) :
    HD44.Target η M κ K b ρ := by
  have w : 0 < exp (-(slack M / √(1/(4096*H))))^4 := by positivity
  apply theorem44_of_smooth cst price l eu mn (show 0 ≤ C+4*B by positivity)
    kn kp (lt_min (lt_min tp w) (limit_pos η M K mn))
  intro n p nn pp rs P law a ha
  obtain ⟨rt,rz⟩ := lt_min_iff.mp rs
  obtain ⟨tu,tw⟩ := lt_min_iff.mp rt
  obtain ⟨q,loc,_,low⟩ := Mill.select mn cst.eta kn kp law.std law.spec rz
  obtain ⟨d⟩ := core n p tu P law a ha q loc low
  exact smooth_of_jets cst ha bound mc m large (small_for_jet mn hp de tw) law.mom mn law.std loc
    (fun _ reg => chart_of_sample mn cst.eta law.std rz loc low reg)
    (fun _ reg => reg_of_limit mn cst.eta law.std rz reg) d
end Correction
end HD44.Six
