import SelfNormalized.Section822RankBracket
import SelfNormalized.Section822OneEnvelope
import SelfNormalized.Section822OneGap

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



/-- The adjustable factor avoids invoking a sixth moment of the original or
refitted empirical cubic. -/
theorem scaled_cubic (a b c h:ℝ) (hn:0≤h):
    h*|a*b*c| ≤ h^2*a^2+(b^4+c^4):=by
  rw [←abs_of_nonneg hn,←abs_mul,sq_abs,abs_le]
  constructor <;> linarith only [sq_nonneg (h*a-b*c),sq_nonneg (h*a+b*c),
    sq_nonneg (b^2-c^2),sq_nonneg (h*a),sq_nonneg (b*c)]

def cubeEntry (P:ProbabilityMeasure (Vec p)) (x:Rows n p) (j l r:Fin p):=
  (raw id x j j-pop id P j j)^2+(triBill x l+triBill x r)

theorem cube_entry [NeZero n] (data:dataClass P M κ U)
    (x:Rows n p) (j l r:Fin p) (h:ℝ) (hn:0≤h) (hu:h≤1):
    h*|(∑i,c3 x j l r i)| ≤ 2*h^2 + cubeEntry P x j l r:=by
  have m(i:Fin n):h*|c3 x j l r i|≤h^2*(centeredDesign id x i j*centeredDesign id x i j)+
      (triRow x l i + triRow x r i):=by
    rw [←sq]
    apply (scaled_cubic _ _ _ h hn).trans
    apply add_le_add le_rfl
    unfold triRow
    apply add_le_add <;> linarith only [sq_nonneg (av id x l/√n),sq_nonneg (av id x r/√n),
      pow_nonneg (abs_nonneg (x i l/√n)) 4,pow_nonneg (abs_nonneg (x i r/√n)) 4,
      sq_nonneg ((x i l/√n)^2),sq_nonneg ((x i r/√n)^2),
      sq_nonneg ((centeredDesign id x i l)^2),sq_nonneg ((centeredDesign id x i r)^2)]
  have k:=sum_le_sum (s:=univ) fun i _=>m i
  rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum,cross_center] at k
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hn).trans (k.trans ?_)
  have a:pop id P j j=1:=by
    change (∫ y, y j * y j ∂(P : Measure (Vec p))) = _
    simpa only [sq] using (Section813.rowMoment_sq data j).mean
  have b:(raw id x-outer (av id x)) j j ≤ 2+(raw id x j j-pop id P j j)^2:=by
    rw [a,Pi.sub_apply,Pi.sub_apply,outer]
    linarith only [sq_nonneg (raw id x j j-3/2),sq_nonneg (av id x j)]
  have u:=mul_le_mul_of_nonneg_left b (sq_nonneg h)
  have v:=mul_le_of_le_one_left (sq_nonneg (raw id x j j-pop id P j j))
    (show h^2≤1 by nlinarith only [hn,hu])
  unfold cubeEntry
  linarith only [u,v,tri_sum x l,tri_sum x r]

theorem cube_orig_charge [NeZero n] (data:dataClass P M κ U) (j l r:Fin p):
    Charge (sample P n) (fun x=>cubeEntry P x j l r) ((M+2*(1+34*M))/n):=by
  have d:=(RefitGram.raw_charge (n:=n) data id j j).add
    ((tri_orig data l).add (tri_orig data r))
  exact ⟨d.meas,d.nn,d.int,d.est.trans_eq (by ring)⟩

theorem cube_refit_charge (wt:weightClass ν B) (mn:0≤M):
    ∃C:ℝ,0<C ∧ ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p)),
      dataClass P M κ U → ∀j l r, Charge ((sample P n).prod (sample ν n))
      (fun z=>cubeEntry P (resample z.1 z.2) j l r) (C/n):=by
  obtain ⟨C,cp,w⟩:=refit_gram (κ:=κ) (U:=U) wt mn
  refine ⟨C+2*(1+34*(16*B^4*M)),by positivity,?_⟩
  intro n p _ _ P data j l r
  have d:=(w n p P data p id j j).add ((tri_charge wt data l).add (tri_charge wt data r))
  exact ⟨d.meas,d.nn,d.int,d.est.trans_eq (by ring)⟩

end OrdinaryWildThreeHalves.EvenFit.One
