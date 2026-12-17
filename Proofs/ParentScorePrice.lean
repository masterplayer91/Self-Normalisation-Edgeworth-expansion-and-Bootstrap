import UniformSignedTransport
import CorrectedScoreRank
import RawAffineCovariance
open MeasureTheory Set Real Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder EmpiricalReservoir

theorem rank_reference_facts {p}(A:M (p+1))(R:Entries (p+1))(g:gram A=Matrix.of R)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η)):
    let z:=upperScatterRadius (R,a)
    diagonalCdf A false z=a ∧ fittedDensity (R,a)=thresholdDensity A z ∧
    ∀w:List (Fin (p+1)),criticalMark w (R,a)=ddWord (factorBox A (fun _=>Iic z)) w 0:=by
  intro z
  have pos(i):0<R i i:=by rw [unit];norm_num
  have cor:CubeDensityChart.corrEntries R=R:=by funext i j;simp [CubeDensityChart.corrEntries,standardized,unit]
  have gc:gram A=Matrix.of (CubeDensityChart.corrEntries R):=by rw [cor,g]
  have gz:z=critical A false a:=(scatterRadius_smooth 1 (by decide) A R pos gc kp Kp sp ep eu ha).2
  have mk(w:List (Fin (p+1))):criticalMark w (R,a)=ddWord (factorBox A (fun _=>Iic z)) w 0:=by
    rw [gz];exact (mark_smooth_law 1 A R pos gc kp Kp sp ep eu ha w).2
  have dg(i):gram A i i=1:=by rw [g];exact unit i
  obtain ⟨C,_,est⟩:=corr_critical p false ep eu kp Kp
  refine ⟨?_,?_,mk⟩
  · rw [gz];exact (est A A dg dg sp sp 0 le_rfl (fun _ _=>by simp) a ha a ha).1
  · simp only [fittedDensity,thresholdDensity,fun i=>mk [i]]

def firstPrice {p}(A:M p)(z:ℝ)(H:Entries p)(v:Vec p)(m:Tensor3 p):ℝ:=
  (locDrift A z v+covBoundary A (Matrix.of H) z)+
    (∑i,∑j,∑k,m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0)/6

theorem rank_first_price {p}(A:M (p+1))(R:Entries (p+1))(g:gram A=Matrix.of R)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))
    (H:Entries (p+1))(c h:ℝ)(m:Tensor3 (p+1)):
    let z:=upperScatterRadius (R,a)
    firstPrice A z (h • H) (fun _=>h*c) (h • m)=h*(cumulantRank R a m+
       (∑i,∑j,criticalMark [i,j] (R,a)*H i j)/2+fittedDensity (R,a)*c):=by
  intro z
  obtain ⟨_,den,mk⟩:=rank_reference_facts A R g unit kp Kp sp ep eu ha
  have f:-(∑i,ddWord (factorBox A (fun _=>Iic z)) [i] 0)=fittedDensity (R,a):=den.symm
  have l:locDrift A z (fun _=>h*c)=h*c*fittedDensity (R,a):=by
    unfold locDrift;rw [←Finset.mul_sum];rw [←f];ring
  have cov:covBoundary A (Matrix.of (h • H)) z=h*((∑i,∑j,criticalMark [i,j] (R,a)*H i j)/2):=by
    unfold covBoundary
    simp only [Matrix.of_apply,Pi.smul_apply,smul_eq_mul,fun i j=>mk [i,j]]
    simp_rw [fun i j=>show h*H i j*ddWord (factorBox A (fun _=>Iic z)) [i,j] 0=h*(ddWord (factorBox A (fun _=>Iic z)) [i,j] 0*H i j) by ring,←Finset.mul_sum]
    ring
  have cu:(∑i,∑j,∑k,(h • m) i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0)/6=h*cumulantRank R a m:=by
    unfold cumulantRank
    simp only [Pi.smul_apply,smul_eq_mul,fun i j k=>mk [i,j,k]]
    simp_rw [fun i j k=>show h*m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0=h*(m i j k*ddWord (factorBox A (fun _=>Iic z)) [i,j,k] 0) by ring,←Finset.mul_sum]
    ring
  unfold firstPrice;rw [l,cov,cu];ring

theorem raw_rank_price {p Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec (p+1))(A:M (p+1))
    (R:Entries (p+1))(g:gram A=Matrix.of R)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))(h:ℝ):
    let z:=upperScatterRadius (R,a);let m:=thirdRow μ X
    firstPrice A z (h • (-rawCovPrice μ X (fun _=>z))) 0 (h • m)=h*rawCubic ((R,a),m):=by
  intro z m
  have c:=rank_first_price A R g unit kp Kp sp ep eu ha (-rawCovPrice μ X (fun _=>z)) 0 h m
  simp only [mul_zero,add_zero] at c
  apply c.trans
  congr 1
  have ex(i j:Fin (p+1)):m j i i=m i i j:=by dsimp [m,thirdRow];apply integral_congr_ae;filter_upwards with x;ring
  have e(i j:Fin (p+1)):criticalMark [i,j] (R,a)*(-rawCovPrice μ X (fun _=>z)) i j=
      (-z/2)*(criticalMark [i,j] (R,a)*(m i j j+m i i j)):=by
    unfold rawCovPrice;change _*(-(z/2*m i j j+z/2*m j i i))=_;rw [ex i j];ring
  have mt(i j k:Fin (p+1)):fittedThird ((R,a),m) i j k=m i j k:=by simp [fittedThird,unit]
  simp only [e,cumulantRank,rawCubic,mt,←Finset.mul_sum]
  dsimp only [z];ring

def chosenShift {p}(b:Bool)(s:FitState p):ℝ:=if b then doubleCubic s else quantCubic s

theorem calibrated_rank_price {p Ω}[MeasurableSpace Ω](μ:Measure Ω)(X:Ω→Vec (p+1))(A:M (p+1))
    (R:Entries (p+1))(g:gram A=Matrix.of R)(cov:secondRow μ X=R)(sy:∀i j,R i j=R j i)(unit:∀i,R i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K)(ep:0<η)(eu:η≤1/2)(ha:a∈Icc η (1-η))
    (ix:∀i,Integrable (fun x=>X x i) μ)(me:∀i,∫x,X x i ∂μ=0)
    (im:∀i j k,Integrable (fun x=>X x i*X x j*X x k) μ)(h:ℝ)(b:Bool):
    let z:=upperScatterRadius (R,a);let m:=thirdRow μ X;let s:FitState (p+1):=((R,a),m)
    firstPrice A z (h • (-covFirst μ X (baseScore μ X h R a))) (fun _=>h*chosenShift b s) (h • m)=
      if b then 0 else h*biasCubic s:=by
  intro z m s
  have c:=rank_first_price A R g unit kp Kp sp ep eu ha (-covFirst μ X (baseScore μ X h R a)) (chosenShift b s) h m
  rw [c]
  have m:=operational_rank_cancellation μ X R cov sy unit kp Kp (g ▸ sp) ep eu ha ix me im h
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,neg_div,←sub_eq_add_neg]
  cases b
  · exact congrArg (h*·) m.2.1
  · simpa using congrArg (h*·) m.2.2
#print axioms raw_rank_price
#print axioms calibrated_rank_price
end SelfNormalized.EmpiricalPrice
