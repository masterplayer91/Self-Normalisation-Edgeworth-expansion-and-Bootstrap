import CurveEvents
open Real
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open PhysicalTail
/-- Exact curvature and a global linear bound valid right down to zero energy. -/
theorem curvature {v:ℝ} (h:-1≤v) :
    0≤1+v/2-sqrt (1+v) ∧
    1+v/2-sqrt (1+v)≤v^2/2 ∧ 1+v/2-sqrt (1+v)≤|v|/2 := by
  let b:=sqrt (1+v)
  have b0:0≤b:=sqrt_nonneg _
  have b2:b^2=1+v:=sq_sqrt (by linarith)
  have eq:1+v/2-b=(b-1)^2/2:=by nlinarith only [b2]
  have rep:(b-1)*(b+1)=v:=by nlinarith only [b2]
  have small:|b-1|≤|v|:=by rw [←rep,abs_mul,abs_of_nonneg (by linarith : 0≤b+1)];exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have t:=pow_le_pow_left₀ (abs_nonneg _) small 2
  rw [sq_abs,sq_abs] at t
  have a:|b-1|≤b+1:=abs_le.mpr ⟨by linarith, by linarith⟩
  have bnd: (b-1)^2≤|v|:=by
    rw [←rep,abs_mul,abs_of_nonneg (by linarith : 0≤b+1),←sq_abs,pow_two]
    exact mul_le_mul_of_nonneg_left a (abs_nonneg _)
  change 0≤1+v/2-b ∧ 1+v/2-b≤v^2/2 ∧ 1+v/2-b≤|v|/2
  rw [eq];exact ⟨by positivity, by linarith only [t], by linarith only [bnd]⟩

def strip (x v B:ℝ):Prop:= x-2*x*v^2≤B ∧ x-x*|v|≤B ∧ B≤x

/-- Actual disagreement of either tail convention with its tangent, localized to one
of the two fixed halves. No event continuity or moment assumption. -/
theorem tangent_cross {z x v w:ℝ} (xn:0≤x) (vmin:-1≤v+w)
    (empty:sqrt (1+(v+w))=0 → z=0) (weak:Bool)
    (different:¬(exceed weak x (z/sqrt (1+(v+w))) ↔ exceed weak x (z-x*(v+w)/2))) :
    strip x v (z-x*(v+w)/2) ∨ strip x w (z-x*(v+w)/2) := by
  let V:=v+w
  let b:=sqrt (1+V)
  let B:=z-x*V/2
  have b0:0≤b:=sqrt_nonneg _
  have b2:b^2=1+V:=sq_sqrt (by dsimp [V];linarith)
  obtain ⟨pos,quad,lin⟩:=curvature (v:=V) vmin
  change 0≤1+V/2-b at pos
  change 1+V/2-b≤V^2/2 at quad
  change 1+V/2-b≤|V|/2 at lin
  have range:x-x*(1+V/2-b)≤B ∧ B≤x:=by
    rcases eq_or_lt_of_le b0 with bz|bp
    · have ez:z=0:=empty bz.symm
      have vm:V= -1:=by rw [←bz] at b2;linarith
      dsimp only [B];rw [ez,vm,←bz];constructor <;> linarith
    · have sep:¬(exceed weak x (z/b) ↔ exceed weak x B):=different
      cases weak
      · change ¬(x<z/b ↔ x<B) at sep
        rw [lt_div_iff₀ bp] at sep
        have one:x*b≤x*(1+V/2):=mul_le_mul_of_nonneg_left (by linarith) xn
        have eqB:B=z-x*V/2:=rfl
        by_cases A:x*b<z
        · have H:¬x<B:=fun hz=>sep ⟨fun _=>hz,fun _=>A⟩
          constructor <;> nlinarith only [A,le_of_not_gt H,eqB]
        · have H:¬x<B:=by
            intro hz;apply A;apply one.trans_lt
            rw [show x*(1+V/2)=x+x*V/2 by ring]
            exact lt_sub_iff_add_lt.mp hz
          exact False.elim (sep (iff_of_false A H))
      · change ¬(x≤z/b ↔ x≤B) at sep
        rw [le_div_iff₀ bp] at sep
        have one:x*b≤x*(1+V/2):=mul_le_mul_of_nonneg_left (by linarith) xn
        have eqB:B=z-x*V/2:=rfl
        by_cases A:x*b≤z
        · have H:¬x≤B:=fun hz=>sep ⟨fun _=>hz,fun _=>A⟩
          constructor <;> nlinarith only [A,lt_of_not_ge H,eqB]
        · have H:¬x≤B:=by
            intro hz;apply A;apply one.trans
            rw [show x*(1+V/2)=x+x*V/2 by ring]
            exact le_sub_iff_add_le.mp hz
          exact False.elim (sep (iff_of_false A H))
  have one {u:ℝ} (hu:|V|≤2*|u|):strip x u B:=by
    have sq:=pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs,mul_pow,sq_abs] at sq
    have q1:=mul_le_mul_of_nonneg_left quad xn
    have q2:=mul_le_mul_of_nonneg_left lin xn
    have sq1:=mul_le_mul_of_nonneg_left sq xn
    have lin1:=mul_le_mul_of_nonneg_left hu xn
    change x-2*x*u^2≤B ∧ x-x*|u|≤B ∧ B≤x
    have sq2:x*(V^2/2)≤2*x*u^2:=by
      calc x*(V^2/2)=(x*V^2)/2 := by ring
           _ ≤ (x*(2^2*u^2))/2 := by gcongr
           _ = 2*x*u^2 := by ring
    have li2:x*(|V|/2)≤x*|u|:=by
      calc x*(|V|/2)=(x*|V|)/2 := by ring
           _ ≤ (x*(2*|u|))/2 := by gcongr
           _ = x*|u| := by ring
    exact ⟨(sub_le_sub_left (q1.trans sq2) x).trans range.1,(sub_le_sub_left (q2.trans li2) x).trans range.1,range.2⟩
  have sum:|V|≤|v|+|w|:=abs_add_le v w
  rcases le_total |v| |w| with i|i
  · exact Or.inr (one (by linarith))
  · exact Or.inl (one (by linarith))
end SelfNormalized.AdaptiveMarks
end
