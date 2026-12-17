import SelfNormalized.Section821OneMoments
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open Section811.Bridge
variable {η M₆:ℝ}


variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}

def cappedPoint (s b t:ℝ):=max s (min b t)
def below (s _b t y:ℝ):=if t<s then 0 else y
def above (_s b t y:ℝ):=if b<t then 1 else y

theorem capped_bounds {b t:ℝ} (sp:0<s) (sb:s≤b):
    0<cappedPoint s b t ∧ s≤cappedPoint s b t ∧ |cappedPoint s b t|≤b:=by
  have h:s≤cappedPoint s b t:=le_max_left ..
  exact ⟨sp.trans_le h,h,(abs_of_pos (sp.trans_le h)).le.trans
    (max_le sb (min_le_left ..))⟩

theorem capped_rank [NeZero p] (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    {s b y:ℝ} (_sb:s≤b):
    let t:=OrdinaryWildThreeHalves.score x
    let d:=|leftFit ν x (cappedPoint s b t)-y|
    below s b t y-d ≤ outerRank ν x ∧ outerRank ν x ≤ above s b t y+d:=by
  intro t d
  have mono:Monotone (leftFit ν x):=fun _ _ le=>measureReal_mono fun _ h=>lt_of_lt_of_le h le
  have q:=abs_le.mp (le_refl d)
  change -d≤leftFit ν x (cappedPoint s b t)-y ∧ leftFit ν x (cappedPoint s b t)-y≤d at q
  have dp:0≤d:=abs_nonneg _
  constructor
  · rw [below]
    split
    · exact le_trans (sub_nonpos.mpr dp) measureReal_nonneg
    · rename_i h
      have l:leftFit ν x (cappedPoint s b t)≤outerRank ν x:=
        mono (max_le (le_of_not_gt h) (min_le_right ..))
      linarith only [l,q.1]
  · rw [above]
    split
    · exact measureReal_le_one.trans (le_add_of_nonneg_right dp)
    · rename_i h
      have l:outerRank ν x≤leftFit ν x (cappedPoint s b t):=
        mono ((min_eq_right (le_of_not_gt h)).ge.trans (le_max_right ..))
      linarith only [l,q.2]

theorem conditional_envelope {V:Rows n p→ℝ} {W:Rows n p×Vec n→ℝ} (x:Rows n p)
    (nn:0≤V x)
    (ctrl:∀d:ℝ,0<d → d≤1 → (sample ν n).real {w|d≤W (x,w)}≤V x/d)
    (ub:t≤1) (bound:∀w,t≤W (x,w)):t≤V x:=by
  rcases le_or_gt t 0 with h|h
  · exact h.trans nn
  have r:=ctrl t h ub
  have ev:{w|t≤W (x,w)}=Set.univ:=Set.eq_univ_iff_forall.mpr bound
  rw [ev,Measure.real,measure_univ,ENNReal.toReal_one,one_le_div h] at r
  exact r

variable [NeZero p]
def topRadius (n p:ℕ) (L:ℝ):=L*√(logSize n p)
def outerVal (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) :=
  projected n P A (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score x)) (gramDiff P x)

def innerVal (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p) (w:Vec n) :=
  projected n P A (cappedPoint s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w)))
    (gramDiff P x+gramNoise id x w)

def early (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=below s (topRadius n p L) (OrdinaryWildThreeHalves.score x) (outerVal P A s L x)
def late (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (x:Rows n p):=above s (topRadius n p L) (OrdinaryWildThreeHalves.score x) (outerVal P A s L x)

def certain (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|above s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal P A s L x w) + W (x,w) < early P A s L x}

def possible (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s L:ℝ) (W:Rows n p×Vec n→ℝ) (x:Rows n p):Set (Vec n):=
  {w|below s (topRadius n p L) (OrdinaryWildThreeHalves.score (resample x w))
    (innerVal P A s L x w) ≤ late P A s L x + W (x,w)}

end OrdinaryWildThreeHalves.EvenFit.One
