import Wild45.Energies
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

namespace Design
variable {ι : Type} {l : Filter ι} {k : ι → ℕ}

theorem sample_good (m : Iso ν) (a : ∀ i, Fin (k i) → ℝ)
    (hv : Tendsto (fun i => varianceSum (a i)) l (𝓝 1))
    (hf : Tendsto (fun i => fourthSum (a i)) l (𝓝 0))
    (hi : Tendsto (fun i => (k i:ℝ)⁻¹) l (𝓝 0))
    (j : ∀ i,Fin (k i)) (X : ∀ i,(Fin (k i) → ℝ) → Rows (k i) 1)
    (ha : Tendsto (fun z => marked ⟨k z.1,j z.1,X z.1 z.2⟩) (chance l (draws ν k)) (𝓝 u))
    (eq : ∀ i w, coef ⟨k i,j i,X i w⟩ = mixRow (a i) w) :
    Tendsto (fun z => (⟨k z.1,j z.1,X z.1 z.2⟩ : Design)) (chance l (draws ν k)) (near u) := by
  have il := hi.comp (chance_fst l (draws ν k))
  refine good _ ha ?_ il ?_ ?_
  · simp only [var,eq];exact mixed_variance m a hv hf
  · simp only [four,eq];exact mixed_four m a hf
  · have e := ((ha.mul il.sqrt).add (mixed_mean m a hv hi)).pow 2
    simp only [Real.sqrt_zero,mul_zero,zero_add,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,Function.comp_def] at e
    refine e.congr ?_
    intro z
    rw [drift,total_identity,eq,←add_mul,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ (k z.1:ℝ)⁻¹)]
    rfl

def draw (s : ℝ) (p : Design) (w : Fin p.n → ℝ) : Design :=
  ⟨p.n,p.i,weighted p.X (setAt p.i w s)⟩

theorem draw_mark (s : ℝ) (p : Design) (w : Fin p.n → ℝ) :
    (draw s p w).marked = s*p.marked := by
  simp only [draw,marked,z,weighted,setAt,if_true,mul_div_assoc]

theorem draw_coef (s : ℝ) (p : Design) (w : Fin p.n → ℝ) :
    (draw s p w).coef = mixRow p.coef w := by
  funext j
  by_cases e : j=p.i <;> simp [draw,coef,z,mixRow,weighted,setAt,e] <;> ring

theorem draw_total (s : ℝ) (p : Design) (w : Fin p.n → ℝ) :
    (draw s p w).total = s*p.marked + dot p.coef w := by
  rw [total_identity,draw_mark,draw_coef];rfl

theorem drawn (m : Weight ν) (u s : ℝ) :
    Tendsto (fun z => draw s z.1 z.2) (chance (near u) (draws ν Design.n)) (near (s*u)) := by
  refine sample_good m.iso coef (lim_var u) (lim_four u) (lim_inv u) Design.i
    (fun p w => weighted p.X (setAt p.i w s)) ?_ (draw_coef s)
  change Tendsto (fun z => (draw s z.1 z.2).marked) (chance (near u) (draws ν Design.n)) (𝓝 (s*u))
  simp only [draw_mark]
  exact ((lim_mark u).comp (chance_fst _ _)).const_mul _
end Design

end Wild45
