import SelfNormalized.Section828Model
import SelfNormalized.Section828GaussBase
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t s U : ℝ} {P : RowLaw p}

variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ} {d₀ x:Rows n p}
    {η K H H₀ B C V T D L L':ℝ} {J:NumSpace p→ℝ}

def closeCut (p:ℕ) (c K U C V T:ℝ):ℝ:=
  cutoffCost (jetSlope p K c V) (fitCost p K c U C T+jetSlope p K c V)
def closeRadius (p:ℕ) (η c K U C V T:ℝ):ℝ:=
  min 1 (fitRadius η (jetSlope p K c V) (fitCost p K c U C T+jetSlope p K c V))
def closeF (p:ℕ) (c K U C V T:ℝ):ℝ:=2*closeCut p c K U C V T+2*(T+16*p)
def closeA (p:ℕ) (c K U C V T:ℝ):ℝ:=jetSlope p K c V+closeCut p c K U C V T
def closeL (p:ℕ) (M η c K U C V T L L':ℝ):ℝ:=
  L+L'+|(1+p*M)/closeRadius p η c K U C V T|

theorem close_pos (p:ℕ) (ep:0<η) (cp:0<c) (kn:0≤K) (un:0≤U)
    (cn:0≤C) (vp:0<V) (tn:0≤T):
    0<closeRadius p η c K U C V T ∧ 0<closeCut p c K U C V T ∧
    0<closeA p c K U C V T ∧ 0<closeF p c K U C V T:=by
  obtain ⟨rp,fp⟩:=jet_radii_pos p ep cp kn un vp tn cn
  have f:0<closeCut p c K U C V T:=fp
  exact ⟨lt_min zero_lt_one rp,f,add_pos (jetSlope_pos p kn cp vp) f,by unfold closeF;positivity⟩

theorem middle_half (ep:0<η) (ha:a∈Icc η (1-η)):a∈Icc (η/2) (1-η/2):=
  ⟨by linarith [ha.1],by linarith [ha.2]⟩

variable [NeZero p] [NeZero n]
theorem close_cut (ep:0<η) (eu:η<1/2) (cp:0<c) (kn:0≤K) (hn:0≤H)
    (un:0≤U) (cn:0≤C) (vp:0<V) (tn:0≤T)
    (q:KernelLaw n T w J) (sym:∀s,w (-s)=w s) (le:1/(n:ℝ)^2≤(η/2)/(16*p))
    (g:CoupledDesign w χ (η/2) c K H B U C V T d₀ x)
    (sm:sixthWidth x≤closeRadius p η c K U C V T)
    (ha:a∈Icc η (1-η)):
    |displacement a x-rankJet w χ x a 1|≤closeCut p c K U C V T*sixthWidth x:=by
  rw [abs_sub_comm]
  have v:=jet_quantile g.design g.lip ep eu cp kn un vp tn hn cn q sym le ha
    (sm.trans (min_le_right ..))
  unfold displacement rankJet
  rw [show ∀m a t:ℝ,t-(a-m)=m-(a-t) by intros;ring]
  exact v

theorem close_size (ep:0<η) (cp:0<c) (kn:0≤K)
    (vp:0<V) (fp:0<closeCut p c K U C V T)
    (g:CoupledDesign w χ (η/2) c K H B U C V T d₀ x)
    (sm:sixthWidth x≤closeRadius p η c K U C V T)
    (ha:a∈Icc η (1-η))
    (est:|displacement a x-rankJet w χ x a 1|≤closeCut p c K U C V T*sixthWidth x):
    |displacement a x|≤closeA p c K U C V T*√(sixthWidth x):=by
  have high:|rankJet w χ x a 1|≤jetSlope p K c V*√(sixthWidth x):=
    (jet_adjust kn g.design.size g.design.damp cp vp.le
      (g.lip.1 _ (jet_in_area (half_pos ep) (middle_half ep ha))) (r:=1) (by norm_num)).2
  have sqrt:sixthWidth x≤√(sixthWidth x):=by
    apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_of_le_one_right (sixthWidth_pos x).le (sm.trans (min_le_left ..))
  have r:=abs_add_le (displacement a x-rankJet w χ x a 1) (rankJet w χ x a 1)
  rw [sub_add_cancel] at r
  rw [closeA,add_mul]
  linarith only [r,est,high,mul_le_mul_of_nonneg_left sqrt fp.le]

#print axioms close_cut
#print axioms close_size
end SelfNormalized.TwoRunBounds.Pop
end
