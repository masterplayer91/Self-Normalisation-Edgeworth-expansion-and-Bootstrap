import SelfNormalized.Section820PriceBox
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

theorem original_gap (gap:projectedGap P 1 u ρ) (up:0<u)
    (j:Fin p) (b t:ℝ) (ht:u≤|t|):
    ‖SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*tangentValue b (y j))‖≤ρ:=by
  have s:=pow_le_pow_left₀ up.le ht 2
  rw [sq_abs] at s
  have h:=gap {j} (Finset.singleton_nonempty _) (by simp) (fun _=>t) (fun _=> -t*b)
    (by simp only [Finset.sum_singleton];exact s.trans (le_add_of_nonneg_right (sq_nonneg _)))
  unfold SelfNormalized.Cramer.phi
  apply le_trans _ h
  apply le_of_eq;congr 1
  apply integral_congr_ae;filter_upwards with x
  simp only [Finset.sum_singleton,tangentValue];congr 1;push_cast;ring

theorem perturb_gap (sc:Score P f A) (gap:projectedGap P 1 u ρ)
    (up:0<u) (j:Fin p) (b t e:ℝ) (ht:u≤|t|)
    (ok:|t| * (|e| * (1+A))≤cushion ρ):
    ‖SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*(tangentValue b (y j)+e*f y))‖
      ≤ρ+cushion ρ:=by
  let g:=fun y:Vec p=>tangentValue b (y j)
  let h:=fun y=>g y+e*f y
  have gm:Measurable g:=by unfold g tangentValue;fun_prop
  have hm:Measurable h:=gm.add (sc.meas.const_mul _)
  have sub: (fun y=>h y-g y)=fun y=>e*f y:=by funext y;unfold h;ring
  have si:Integrable (fun y=>h y-g y) (P:Measure (Vec p)):=by rw [sub];exact sc.int.const_mul _
  have q:=chf_map_perturb (P:Measure (Vec p)) hm gm si t
  simp_rw [show ∀y,h y-g y=e*f y from fun y=>congrFun sub y] at q
  simp_rw [abs_mul] at q
  rw [integral_const_mul] at q
  have map_phi (d:Vec p→ℝ) (dm:Measurable d):
      chf ((P:Measure (Vec p)).map d) t=
        SelfNormalized.Cramer.phi (P:Measure (Vec p)) (fun y=>t*d y):=by
    rw [chf,integral_map dm.aemeasurable (by apply Continuous.aestronglyMeasurable;fun_prop)];rfl
  rw [map_phi h hm,map_phi g gm] at q
  refine (norm_le_insert' _ _).trans (add_le_add (original_gap gap up j b t ht) (q.trans ?_))
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (score_abs sc)
    (abs_nonneg _)) (abs_nonneg _)).trans ok

end OrdinaryWildThreeHalves.EvenFit.Moving
