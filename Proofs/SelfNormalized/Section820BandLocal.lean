import SelfNormalized.Section820BandRaw
import SelfNormalized.Section820Proxy
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip EvenFit
set_option maxHeartbeats 1800000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U:ℝ}
/-- The two active-row lemmas of OrdinaryWildThreeHalves localized to one
retained injection. There is no condition at artificial filler coordinates. -/
theorem local_active_lower {n p k:ℕ} [NeZero n] (J:Fin k↪Fin p) (x:Rows n p)
    {A κ hi H:ℝ} (hn:0≤hi) (en:A*(k:ℝ)^2≤hi^2) (spec:∀v:Vec k,(κ/2)*energy v≤∑i∈activeRows J (A*(k:ℝ)^2) x,(project (cutCore hi J x) v i)^2)
    (bound:∀j,|retMeanVec J x j|≤H) (small:(k:ℝ)*H^2≤κ/8) (y:Vec k):
    (κ/8)*energy y≤∑i∈activeRows J (A*(k:ℝ)^2) x,(project (centeredDesign J x) y i)^2:=by
  let I:=activeRows J (A*(k:ℝ)^2) x
  let z:=project (cutCore hi J x) y
  let m:=retProjectedShift J x y
  have raw:(κ/2)*energy y≤∑i∈I,(z i)^2:=spec y
  have sz:=ret_shift_energy J x y bound
  have ic:(I.card:ℝ)≤n:=by exact_mod_cast (show I.card≤n by simpa using Finset.card_le_univ I)
  have npos:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have yn:0≤energy y:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have pen:(I.card:ℝ)*m^2≤κ/8*energy y:=by
    have a:= (le_div_iff₀ npos).1 sz
    apply (mul_le_mul_of_nonneg_right ic (sq_nonneg m)).trans
    exact ((mul_comm ..).le.trans a).trans (mul_le_mul_of_nonneg_right small yn)
  have eq:(∑i∈I,(project (centeredDesign J x) y i)^2)=∑i∈I,(z i-m)^2:=by
    apply Finset.sum_congr rfl;intro i hi';rw [ret_centered_active_proj J x y hn en hi']
  change _≤∑i∈I,_
  rw [eq]
  exact (show κ/8*energy y≤(∑i∈I,(z i)^2)/2-(I.card:ℝ)*m^2 by linarith only [raw,pen]).trans (shifted_active_energy I z m)

theorem local_centered_band {n p k:ℕ} [NeZero n] (J:Fin k↪Fin p) (x:Rows n p)
    {κ A B top mid h:ℝ} (kp:0<κ) (an:0≤A) (bn:0≤B) (mn:0≤mid) (mt:mid≤top)
    (core:A*(k:ℝ)^2≤mid^2) (spec:∀v:Vec k,(κ/2)*energy v≤∑i∈activeRows J (A*(k:ℝ)^2) x,(project (cutCore top J x) v i)^2)
    (bd:∀j,|retMeanVec J x j|≤h) (small:h^2≤1) (low:(k:ℝ)*h^2≤κ/8)
    (cols:∀j i,|x i (J j)|≤top) (θ:Vec k) (ye:energy θ≤(retFreq n k A B)^2):
    bandConditions B (centeredDesign J x) (alignedCore mid J x) θ
      (retBand n k A B κ top mid h (∑j,|θ j|)) (activeRows J (A*(k:ℝ)^2) x):=by
  have en:A*(k:ℝ)^2≤top^2:=core.trans (pow_le_pow_left₀ mn mt 2)
  have q:0<min (1/4:ℝ) ((2/π^2)*exp (-4)):=by positivity
  have pr(_i:Fin n)(c:ℝ)(f:Vec k)(fc:∀j,|f j|≤c):
      |∑j,((f j-retMeanVec J x j)/sqrt n)*θ j|≤(c+h)*(∑j,|θ j|)/sqrt n:=by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_
    rw [Finset.mul_sum,Finset.sum_div];apply Finset.sum_le_sum;intro j _
    rw [abs_mul,abs_div,abs_of_nonneg (sqrt_nonneg _)]
    have a:|f j-retMeanVec J x j|≤c+h:=(abs_sub ..).trans (add_le_add (fc j) (bd j))
    exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right a (sqrt_nonneg _)) (abs_nonneg _)).trans_eq (by ring)
  have up(i:Fin n):|project (centeredDesign J x) θ i|≤(top+h)*(∑j,|θ j|)/sqrt n:=
    pr i top (fun j=>x i (J j)) (fun j=>cols j i)
  have cm(i:Fin n):|project (alignedCore mid J x) θ i|≤(mid+h)*(∑j,|θ j|)/sqrt n:=by
    simpa only [project,alignedCore,cutCore,designShift,retMeanVec,←sub_div] using
      pr i mid (fun j=>cut mid (x i (J j))) (fun j=>abs_cut_cap mn _)
  have pp:0<2*(1+B):=by positivity
  have smallcap(y:Vec k)(yb:energy y≤(retFreq n k A B)^2)(i:Fin n)(ai:i∈activeRows J (A*(k:ℝ)^2) x):
      |project (centeredDesign J x) y i| *(2*(1+B))≤1:=
    (le_div_iff₀ pp).1 (ret_active_band_proj J x an bn bd small ai y yb)
  refine ⟨q,(min_le_left ..).trans (by norm_num),?_,by norm_num [retBand],by dsimp [retBand];positivity,
       fun i ai=>aligned_core_on_active_rows J x mn core ai,fun i=>mul_le_mul_of_nonneg_right (up i) bn,
       fun i=>div_le_div_of_nonneg_right (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cm i) 2) (by norm_num),?_,?_,?_⟩
  · change 2*min (1/4:ℝ) ((2/π^2)*exp (-4))≤(4/π^2)*exp (-4*1)
    have z:=min_le_right (1/4:ℝ) ((2/π^2)*exp (-4))
    simp only [mul_one];exact (mul_le_mul_of_nonneg_left z (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)
  · intro i ai;have z:=smallcap θ ye i ai
    apply (mul_le_mul_of_nonneg_left (show B≤2*(1+B) by linarith only [bn]) (abs_nonneg _)).trans z
  · intro y yb i ai;have z:=smallcap y yb i ai
    have x0:=abs_nonneg (project (centeredDesign J x) y i)
    have le1:|project (centeredDesign J x) y i|≤1:=(le_mul_of_one_le_right x0 (by linarith only [bn]:1≤2*(1+B))).trans z
    refine ⟨((mul_le_mul_of_nonneg_left (show 2*B≤2*(1+B) by linarith) x0).trans z).trans (by linarith only [Real.one_le_pi_div_two]),?_⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ x0 le1 2
  · exact fun y=>local_active_lower J x (mn.trans mt) en spec bd low y

end OrdinaryWildThreeHalves.EvenFit.One
