/-
  Data fields of `LinConsts` on good weights: the diagonal relative variance change `eW x w j j`
  equals `quadQ − linW²/n`, so `|eW| ≤ 1/2` once `|quadQ| ≤ 1/4` and `|linW| ≤ √n/2`.
-/
import SelfNormalized.Section814ErrAssembly

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n : ℕ}

theorem eW_diag_eq {p : ℕ} (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) :
    eW x w j j = quadQ (colA x j) w - linW (colA x j) w ^ 2 / n := by
  unfold eW Qw Q0
  have h := sum_dev_resample x w j hn hD
  simp only [← sq] at h ⊢
  rw [h, Real.sqrt_sq hD.le]
  field_simp
  ring

theorem eW_diag_le {p : ℕ} (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) (hQ : |quadQ (colA x j) w| ≤ 1 / 4)
    (hL : |linW (colA x j) w| ≤ Real.sqrt n / 2) : |eW x w j j| ≤ 1 / 2 := by
  rw [eW_diag_eq x w j hn hD]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hL2 : linW (colA x j) w ^ 2 / n ≤ 1 / 4 := by
    rw [div_le_iff₀ hn']
    have := sq_le_sq' (abs_le.1 hL).1 (abs_le.1 hL).2
    rw [div_pow, Real.sq_sqrt hn'.le] at this
    linarith
  have hL0 : 0 ≤ linW (colA x j) w ^ 2 / n := by positivity
  rw [abs_le] at hQ ⊢
  constructor <;> linarith [hQ.1, hQ.2]

end Section811
end OrdinaryWildThreeHalves
