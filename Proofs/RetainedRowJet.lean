import MixedRowCoefficient
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeTensorMoments

def levelForm (Q₁ Q₂ B₁₁ B₁₂ B₂₂:RowPlane→ℝ):RowPlane→ℝ:=
  rowMonomial 4 0 Q₁ + rowMonomial 0 4 Q₂ + rowMonomial 6 0 B₁₁ + rowMonomial 3 3 B₁₂ + rowMonomial 0 6 B₂₂

theorem monomial_smooth (i j r:ℕ){f:RowPlane→ℝ}(sf:ContDiff ℝ r f):ContDiff ℝ r (rowMonomial i j f):=
  ((contDiff_fst.pow i).mul (contDiff_snd.pow j)).mul sf

theorem level_smooth (r:ℕ)(Q₁ Q₂ B₁₁ B₁₂ B₂₂:RowPlane→ℝ)(q₁:ContDiff ℝ r Q₁)(q₂:ContDiff ℝ r Q₂)
    (b₁:ContDiff ℝ r B₁₁)(b₂:ContDiff ℝ r B₁₂)(b₃:ContDiff ℝ r B₂₂):
    ContDiff ℝ r (levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂):=
  ((((monomial_smooth 4 0 r q₁).add (monomial_smooth 0 4 r q₂)).add (monomial_smooth 6 0 r b₁)).add
    (monomial_smooth 3 3 r b₂)).add (monomial_smooth 0 6 r b₃)

private theorem decompose (i j:ℕ)(Q₁ Q₂ B₁₁ B₁₂ B₂₂:RowPlane→ℝ)
    (q₁:ContDiff ℝ (i+j:ℕ) Q₁)(q₂:ContDiff ℝ (i+j:ℕ) Q₂)(b₁:ContDiff ℝ (i+j:ℕ) B₁₁)
    (b₂:ContDiff ℝ (i+j:ℕ) B₁₂)(b₃:ContDiff ℝ (i+j:ℕ) B₂₂):
    rowCoefficient i j (levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂)=
      rowCoefficient i j (rowMonomial 4 0 Q₁)+rowCoefficient i j (rowMonomial 0 4 Q₂)+
      rowCoefficient i j (rowMonomial 6 0 B₁₁)+rowCoefficient i j (rowMonomial 3 3 B₁₂)+rowCoefficient i j (rowMonomial 0 6 B₂₂):=by
  have a:=monomial_smooth 4 0 _ q₁;have b:=monomial_smooth 0 4 _ q₂;have c:=monomial_smooth 6 0 _ b₁
  have d:=monomial_smooth 3 3 _ b₂;have e:=monomial_smooth 0 6 _ b₃
  have ab:ContDiff ℝ (i+j:ℕ) (rowMonomial 4 0 Q₁+rowMonomial 0 4 Q₂):=a.add b
  have abc:ContDiff ℝ (i+j:ℕ) (rowMonomial 4 0 Q₁+rowMonomial 0 4 Q₂+rowMonomial 6 0 B₁₁):=ab.add c
  have abcd:ContDiff ℝ (i+j:ℕ) (rowMonomial 4 0 Q₁+rowMonomial 0 4 Q₂+rowMonomial 6 0 B₁₁+rowMonomial 3 3 B₁₂):=abc.add d
  unfold levelForm;rw [coefficient_add _ _ abcd e,coefficient_add _ _ abc d,coefficient_add _ _ ab c,coefficient_add _ _ a b]

theorem retained_response (Q₁ Q₂ B₁₁ B₁₂ B₂₂:RowPlane→ℝ)
    (q₁:ContDiff ℝ 6 Q₁)(q₂:ContDiff ℝ 6 Q₂)(b₁:ContDiff ℝ 6 B₁₁)(b₂:ContDiff ℝ 6 B₁₂)(b₃:ContDiff ℝ 6 B₂₂):
    let f:=levelForm Q₁ Q₂ B₁₁ B₁₂ B₂₂
    rowCoefficient 4 0 f=Q₁ (0,0) ∧ rowCoefficient 3 3 f=B₁₂ (0,0):=by
  intro f
  have x {i j m:ℕ}{g:RowPlane→ℝ}(s:ContDiff ℝ (i+j:ℕ) g)(lt:i<m):
      rowCoefficient i j (rowMonomial m 0 g)=0:=by
    rw [show rowMonomial m 0 g=fun w=>w.1^m*g w by funext w;simp [rowMonomial]];exact x_surplus g s lt
  have y {i j n:ℕ}{g:RowPlane→ℝ}(s:ContDiff ℝ (i+j:ℕ) g)(lt:j<n):
      rowCoefficient i j (rowMonomial 0 n g)=0:=by
    rw [show rowMonomial 0 n g=fun w=>w.2^n*g w by funext w;simp [rowMonomial]];exact y_surplus g s lt
  have a:((4+0:ℕ):WithTop ℕ∞)≤6:=by exact_mod_cast (by decide:4+0≤6)
  constructor
  · rw [decompose 4 0 _ _ _ _ _ (q₁.of_le a) (q₂.of_le a) (b₁.of_le a) (b₂.of_le a) (b₃.of_le a),shifted_row_coefficient Q₁ (q₁.of_le a) le_rfl le_rfl,
     y (q₂.of_le a) (by decide:0<4),x (b₁.of_le a) (by decide:4<6),y (b₃.of_le a) (by decide:0<6)]
    have k:rowCoefficient 4 0 (rowMonomial 3 3 B₁₂)=0:=by
      have n:=y_surplus (fun w:RowPlane=>w.1^3*B₁₂ w) ((contDiff_fst.pow 3).mul (b₂.of_le a)) (by decide:0<3) (i:=4)
      convert n using 2;funext w;unfold rowMonomial;ring
    rw [k];simp
  · rw [decompose 3 3 _ _ _ _ _ q₁ q₂ b₁ b₂ b₃,x q₁ (by decide:3<4),y q₂ (by decide:3<4),x b₁ (by decide:3<6),
      shifted_row_coefficient B₁₂ b₂ le_rfl le_rfl,y b₃ (by decide:3<6)];simp
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.retained_response
