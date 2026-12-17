import SelfNormalized.Section827MixExact
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n]
def shield (x:Fin p→ℝ):ℝ:=2*(1+rowAmp x^6)
theorem shield_one (x:Fin p→ℝ):1≤shield x:=by unfold shield;linarith [show 0≤rowAmp x^6 by positivity]
theorem shield_int (hm:momentBound P 6 M) (n:ℕ):
    Integrable (fun x:Rows n p=>∏i,shield (x i)) (sample P n):=by
  let ms:∀_:Fin n,MeasureSpace (Fin p→ℝ):=fun _=>⟨P⟩
  have sf:∀i:Fin n,@SigmaFinite _ _ (@MeasureSpace.volume _ (ms i)) :=
    fun _=>inferInstanceAs (SigmaFinite (P:Measure (Fin p→ℝ)))
  have hi:Integrable (shield (p:=p)) (P:Measure (Fin p→ℝ)):=
    ((integrable_const _).add (six_amp_int P M hm).1).const_mul _
  exact @Integrable.fintype_prod_dep ℝ _ (Fin n) _ (fun _=>Fin p→ℝ) (fun _=>shield) ms sf (fun _=>hi)

theorem shield_bound (x:Rows n p) (z:RankPlane p) (i:Fin n):
    ‖jetCubic x z i‖ ≤ shield (x i)*freqAmp z^6 ∧
    ‖jetQuartic 1 x z i‖ ≤ shield (x i)*freqAmp z^6:=by
  have nn:1≤√(n:ℝ):=Real.one_le_sqrt.mpr (by exact_mod_cast NeZero.pos n)
  have h:=freqAmp_ge z
  have r:=rowAmp_nn (x i)
  have s:freqAmp z*rowAmp (x i)/√(n:ℝ)≤freqAmp z*rowAmp (x i):=div_le_self (by positivity) nn
  have b(k:ℕ)(hk:k≤6):(freqAmp z*rowAmp (x i)/√(n:ℝ))^k≤
      (1+rowAmp (x i)^6)*freqAmp z^6:=by
    refine (pow_le_pow_left₀ (by positivity) s _).trans ?_
    rw [mul_pow,mul_comm]
    apply mul_le_mul _ (pow_le_pow_right₀ h hk) (by positivity) (by positivity)
    rcases le_total (rowAmp (x i)) 1 with l|l
    · exact (pow_le_one₀ r l).trans (le_add_of_nonneg_right (by positivity))
    exact (pow_le_pow_right₀ l hk).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨f,g⟩:=low_slots (x i) z n
  refine ⟨(odd_price f g).trans ?_,(mix_even_price f _).trans ?_⟩
  · unfold shield;linarith only [b 3 (by decide)]
  · unfold shield;linarith only [b 4 (by decide),
      show 0≤(1+rowAmp (x i)^6)*freqAmp z^6 by positivity]

def shieldAll (x:Rows n p):ℝ:=∏i,shield (x i)

theorem shield_prod (x:Rows n p) (z:RankPlane p) (j:Fin n→ℂ)
    (h:∀i,‖j i‖≤shield (x i)*freqAmp z^6) (D:Finset (Fin n)) (d:D.card≤2):
    ‖∏i∈D,j i‖≤shieldAll x *freqAmp z^12:=by
  rw [norm_prod]
  refine (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>h i)).trans ?_
  rw [Finset.prod_mul_distrib,Finset.prod_const,←pow_mul]
  have g:1≤∏i∈Finset.univ \ D,shield (x i):=by
    simpa using (Finset.prod_le_prod (s:=Finset.univ \ D) (f:=fun _=>1) (g:=fun i=>shield (x i))
      (fun _ _=>zero_le_one) (fun i _=>shield_one _))
  have r:0≤∏i∈D,shield (x i):=Finset.prod_nonneg (fun i _=>zero_le_one.trans (shield_one _))
  have le:(∏i∈D,shield (x i))≤shieldAll x:=by
    unfold shieldAll
    rw [←Finset.prod_sdiff (Finset.subset_univ D)]
    exact le_mul_of_one_le_left r g
  have fg:=freqAmp_ge z
  exact mul_le_mul le (pow_le_pow_right₀ (freqAmp_ge _) (by omega)) (by positivity) (r.trans le)

end SelfNormalized.TwoRunBounds.Pop
end
