import EmpiricalComponentInheritance
import FittedFace
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.TrueBoundedComponent
open EmpiricalTwoBands EmpiricalFrequency PolynomialBandShift

def retained {n p:ℕ}(K:ℝ)(z:Fin n→V p):Finset (Fin n):=univ.filter fun i=>‖z i‖≤K

theorem retained_weight {n p:ℕ}(K:ℝ)(z:Fin n→V p)(hn:0<n):
    1-markFrac (fun i=>flag K (z i))=((retained K z).card:ℝ)/(n:ℝ):=by
  classical
  have h:(∑i,(1-flag K (z i)))=((retained K z).card:ℝ):=by
    simp only [retained,flag]
    simp_rw [show ∀x:ℝ,(1-(if K<x then 1 else 0):ℝ)=(if x≤K then 1 else 0) by intro x;by_cases h:x≤K <;> simp [h,not_lt.mpr,lt_of_not_ge]]
    rw [←Finset.sum_filter];simp
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have pos:(n:ℝ)≠0:=by exact_mod_cast hn.ne'
  unfold markFrac
  rw [eq_div_iff pos,←h]
  field_simp

def retainedLaw {n p:ℕ}(K:ℝ)(z:Fin n→V p)(nz:(retained K z).Nonempty):Measure (Fin n):=
    (PMF.uniformOfFinset (retained K z) nz).toMeasure

instance {n p:ℕ}(K:ℝ)(z:Fin n→V p)(nz:(retained K z).Nonempty):IsProbabilityMeasure (retainedLaw K z nz):=
  inferInstanceAs (IsProbabilityMeasure (PMF.uniformOfFinset (retained K z) nz).toMeasure)

theorem retained_eq {n p:ℕ}(K:ℝ)(z:Fin n→V p)(hn:0<n)(nz:(retained K z).Nonempty)(f:Fin n→ℂ):
    (∫i,f i ∂retainedLaw K z nz)=cutAvg (fun i=>flag K (z i)) f:=by
  classical
  let S:=retained K z
  have pos:(n:ℂ)≠0:=by exact_mod_cast hn.ne'
  have card:(S.card:ℂ)≠0:=by exact_mod_cast (Finset.card_pos.mpr nz).ne'
  have coeff (i:Fin n): ((PMF.uniformOfFinset S nz i).toReal:ℂ)=(if i∈S then ((S.card:ℂ))⁻¹ else 0):=by
    by_cases hi:i∈S <;>simp [PMF.uniformOfFinset_apply,hi]
  have w(i:Fin n):1-(flag K (z i):ℂ)=(if i∈S then 1 else 0):=by
    by_cases h:‖z i‖≤K <;>simp [S,retained,flag,h,not_lt.mpr,lt_of_not_ge]
  unfold retainedLaw cutAvg EmpiricalFrequency.average
  rw [PMF.integral_eq_sum,retained_weight K z hn]
  change (∑i,((PMF.uniformOfFinset S nz) i).toReal • f i)=_
  simp only [id_eq,Complex.real_smul,coeff,w,Complex.ofReal_div,Complex.ofReal_natCast,ite_mul,one_mul,zero_mul]
  change _ = (n:ℂ)⁻¹*(∑i,if i∈S then f i else 0)/((S.card:ℂ)/(n:ℂ))
  rw [←Finset.sum_filter,←Finset.sum_filter,←Finset.mul_sum]
  field_simp
  <;>ring

theorem retained_nonempty {n p:ℕ}(K:ℝ)(z:Fin n→V p)(hn:0<n)
    (small:markFrac (fun i=>flag K (z i))<1):(retained K z).Nonempty:=by
  apply Finset.card_pos.mp
  have a:0<1-markFrac (fun i=>flag K (z i)):=by linarith
  rw [retained_weight K z hn] at a
  exact_mod_cast (div_pos_iff_of_pos_right (by exact_mod_cast hn : (0:ℝ)<n)).mp a

theorem retained_lift_gap {p k d n:ℕ}(F:Frame p k d)(K D b R ρ θ:ℝ)(z:Fin n→V p)
    (hn:0<n)(hθ:θ≤1)(hs:goodSample F K D b R ρ θ z)(m:V p)(h:‖m‖≤D):
    let nz:=retained_nonempty K z hn (hs.1.trans_le hθ)
    ∀t∈band b R,‖∫i,liftedPhase (fun j i=>features F j (z i+m)) t i ∂retainedLaw K z nz‖≤ρ:=by
  dsimp only
  intro t ht
  rw [retained_eq K z hn]
  exact (hs.2 m h t ht).le
end SelfNormalized.TrueBoundedComponent
