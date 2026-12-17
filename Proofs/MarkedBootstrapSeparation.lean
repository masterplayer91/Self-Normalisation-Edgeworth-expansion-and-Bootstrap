import ActualOneMarkCoverage
import MarkedCountPoisson
open Real Filter Set MeasureTheory
open scoped Topology Classical
noncomputable section
namespace SelfNormalized.MarkedBootstrapSeparation
open Specification Experiments EmpiricalRankEvents EmpiricalCalibration EmpiricalContamination
variable {n p:ℕ} [NeZero n] [NeZero p]
theorem table_mono (x:Rows n p){S U:Set (Rows n p)}(h:S⊆U):empirical x S≤empirical x U:=
 freq_mono (fun _ i=>h i)

theorem positive_mark (x:Rows n p){η a b:ℝ}
 (ep:0<η)(eu:η≤1/2)(ap:0<a)(au:a≤1)(ab:a≤b)(lb:η/2≤b)
 (r:b≤leftRank .upper x)(outer:a≤empirical x {y|leftRank .upper y≤b}):
 ¬empiricalSingle .upper x a ∧ ¬empiricalDouble .upper x η a:=by
 rw [empirical_direct_order _ _ ap au,double_exact _ _ ep (by linarith) ap au]
 have m:a≤nestedInclusiveRank .upper x:=outer.trans (table_mono x (fun _ h=>le_trans h r))
 exact ⟨not_lt_of_ge (ab.trans r),fun H=>H.2.elim (not_lt_of_ge (lb.trans r)) (not_lt_of_ge m)⟩

theorem negative_mark (x:Rows n p){η a b:ℝ}
 (ep:0<η)(eu:η≤1/2)(ap:0<a)(au:a≤1)(ba:b≤a)(ub:b≤1-η/2)
 (r:leftRank .upper x<b)(outer:empirical x {y|leftRank .upper y<b}<a):
 empiricalSingle .upper x a ∧ empiricalDouble .upper x η a:=by
 rw [empirical_direct_order _ _ ap au,double_exact _ _ ep (by linarith) ap au]
 have m:nestedInclusiveRank .upper x<a:=(table_mono x (fun _ h=>lt_of_le_of_lt h r)).trans_lt outer
 exact ⟨r.trans_le ba,r.trans_le ub,Or.inr m⟩

theorem absolute_mark (x:Rows n p){a b:ℝ}(ap:0<a)(au:a≤1)
 (r:a≤leftRank .absolute x)(br:b<empiricalRank x)
 (outer:a≤empirical x {y|empiricalRank y≤b}):
 ¬empiricalSingle .absolute x a ∧ ¬prepivot x a:=by
 rw [empirical_direct_order _ _ ap au,prepivot_exact _ ap au]
 exact ⟨not_lt_of_ge r,not_lt_of_ge (outer.trans (table_mono x (fun _ h=>lt_of_le_of_lt h br)))⟩

/-- A separation of the actual average one-row response forces a lower
bound on one of the two actual coverage errors, at the very same level. -/
theorem pair {Ω:Type*}[MeasurableSpace Ω](β:Measure Bool)[IsProbabilityMeasure β](μ:Measure Ω)[IsProbabilityMeasure μ]
 (Y Z:Ω→Vec p)(my:Measurable Y)(mz:Measurable Z)(j:Method){η a d:ℝ}
 (ep:0<η)(eh:η≤1/2)(ha:a∈Icc η (1-η)):
 let P:=mixtureRows β μ Y Z my mz
 let F:=fixedMass μ Y Z {x:Rows n p|rule j η x a}
 let u:=β.real {true}
 (n:ℝ)*d≤|∑i,(F {i}-F ∅)| → (n:ℝ)*u≤d/2 →
 (n:ℝ)*u*d/4≤max |coverage P (rule (n:=n) j η) a-a| |F ∅-a|:=by
 intro P F u sep small
 have H:=bootstrap_coverage_one_mark (n:=n) β μ Y Z my mz j ep eh ha
 let C:=coverage P (rule (n:=n) j η) a
 let V:=u*∑i,(F {i}-F ∅)
 change |C-F ∅-V|≤_ at H
 have un:0≤u:=measureReal_nonneg
 have s0: (n:ℝ)*u*d ≤ |V|:=by dsimp [V]; rw [abs_mul,abs_of_nonneg un];nlinarith only [mul_le_mul_of_nonneg_left sep un]
 have e:=abs_sub_abs_le_abs_sub V (C-F ∅)
 rw [abs_sub_comm V] at e
 have tr:=abs_sub_le C a (F ∅)
 rw [abs_sub_comm a] at tr
 change _≤max |C-a| |F ∅-a|
 nlinarith only [s0,e,H,tr,le_max_left |C-a| |F ∅-a|,le_max_right |C-a| |F ∅-a|,
  mul_le_mul_of_nonneg_left small (mul_nonneg (Nat.cast_nonneg n) un),mul_nonneg (Nat.cast_nonneg n) (sq_nonneg u)]
end SelfNormalized.MarkedBootstrapSeparation
#print axioms SelfNormalized.MarkedBootstrapSeparation.pair
