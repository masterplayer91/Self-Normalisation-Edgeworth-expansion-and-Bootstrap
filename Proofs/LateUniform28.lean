import LateKernel28
import ShortCenterJensen
import MixR28Weighted
/-! Uniform control of all prefixes with few residual Gaussian rows. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology Matrix ContDiff
variable {p n s k : ℕ} {C D q M b ρ L κ K : ℝ}

def Desmooth28 (p s : ℕ) (q M b ρ : ℝ) : Prop :=
  ∀ᶠ L : ℝ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    ∀ m : ℕ, m ≤ n → n ≤ 8*m → ∀ P : RowLaw p, momentBound P q M →
    projectedGap P p b ρ → ∀ B, isRectangle B → ∀ u w : State p, ‖u‖ ≤ (s:ℝ) →
    ‖w.1‖ ≤ (n:ℝ) →
    |exact28 P L m n B w u -
      ∫ z, Smooth.smoothLaw P L m n ((n:ℝ)^(-((6*s+4:ℕ):ℝ))) z *
        accept Shield.denom B (u+w+inject n z)| ≤ C*stepSize n^(3*s)

theorem late28 (p s : ℕ) (hp : 0 < p) (q3 : 3 ≤ q)
    (m0 : 0 ≤ M) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (ha : Horizontal p s) (noise : Desmooth28 p s q M b ρ) :
    ∀ᶠ L : ℝ in atTop, ApproxOn (fun n i => ¬ Early s n i) L p s q M κ K b ρ := by
  have qp : 0 < q := by linarith
  have hpw : 0 ≤ ((6*s+4:ℕ):ℝ) := by positivity
  have regular := Smooth.bounded_smoothing p (3*s) hp qp M bp r0 r1 hpw
  obtain ⟨T,tn,ht⟩ := offset_moment p (6*s) q3 m0
  obtain ⟨V,vn,hv⟩ := paired_moment p (6*s)
  filter_upwards [noise,regular,discard_small p (M:=M) qp r1] with L hl hk hd
  obtain ⟨C,cp,c⟩ := hl
  obtain ⟨R,rp,sm⟩ := hk
  obtain ⟨D,dn,hD⟩ := sliced_of_horizontal p s rp.le ha
  refine ⟨(1+C+D)*(V*T),by positivity,?_⟩
  have tail : ∀ᶠ n : ℕ in atTop, L ≤ √(n:ℝ) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (L^2))] with n hn
    exact (le_sqrt hd.1.le (Nat.cast_nonneg n)).mpr hn
  filter_upwards [c,sm,tail,eventually_gt_atTop 0] with n c' sm' tail' np
  intro n2 P A std mom sp fac gap B rect i hi few
  have mb : MeasurableSet B := by
    obtain ⟨I,hI,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply _) (hI j).measurableSet
  have prob := (hd.2 P mom).trans_lt (show (1-ρ)/4 < 1 by linarith)
  let m := ⌈(n:ℝ)/8⌉₊
  let g := n-(i+s)
  have mn : m ≤ n := Nat.ceil_le.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have nm : n ≤ 8*m := by
    have me : (n:ℝ)/8 ≤ (m:ℝ) := Nat.le_ceil _
    exact_mod_cast (show (n:ℝ) ≤ 8*(m:ℝ) by linarith)
  have law : Refresh28 P L n i m :=
    offset_law P prob (by omega) tail' (bounded_choice n2 hi (lt_of_not_ge few))
  obtain ⟨a1,a2⟩ := ht n i m np (by omega) P L hd.1 prob std mom law
  obtain ⟨b1,b2⟩ := hv P A std fac n i m g np (Nat.sub_le ..) L a1
  have strong := (sm' m mn nm P mom gap).2
  exact residual_approx28 (g:=g) P A np cp.le dn mb prob law b1
    (b2.trans (mul_le_mul_of_nonneg_left a2 vn)) strong.1.continuous.measurable
    (hD _ strong B mb n) (c' m mn nm P mom gap B rect)

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.late28
