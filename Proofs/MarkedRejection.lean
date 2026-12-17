import MarkedInnerRanks
namespace SelfNormalized.MarkedRejection
open Real Finset Filter Experiments EmpiricalCalibration EmpiricalRankEvents MarkedRoot MarkedNoise MarkedScoreBands MarkedCountBands MarkedRankBounds MarkedBootstrapSeparation
open scoped Topology Classical
noncomputable section
theorem all_rules {η a:ℝ}(ep:0<η)(eu:η≤1/2)(ap:0<a)(au:a≤0.53):
 ∀ᶠ m:ℕ in atTop,let n:=m+1
 ∀(g:Fin n→ℝ)(S:Finset (Fin n))(A t u v:ℝ),S.card=1→0<A→0<t→0<u→0<v→
 t≤u→u≤v→v≤(0.001*A)^2→2*t/u≤0.005→2*u/v≤0.005→sqrt n*(2/n)≤0.001→
 good g t→∀j:Method,¬rule j η (sample g S A 0) a:=by
 filter_upwards [(tendsto_add_atTop_nat 1).eventually eventual_bands] with m bands
 intro n
 intro g S A t u v sc Ap tp up vp tu uv price loss loss' shift gg
 obtain ⟨m0,m1,m2,m45,m02,m0145⟩:=bands
 have sh(k:ℕ)(h:k≤2):sqrt n*((k:ℝ)/n)≤0.001:=by
   apply le_trans _ shift;gcongr;exact_mod_cast h
 let X:=sample g S A 0
 have base:0.85<root X:=by
   have z:=good_score g S 0 Ap gg ((tu.trans uv).trans price) (sh 0 (by decide))
   simpa [X,sc] using z.1 ⟨rfl,sc⟩
 obtain ⟨ur,ar⟩:=outer_ranks g S sc Ap up (uv.trans price) (sh _ (by omega))
   (le_trans (by gcongr;exact gg.2) loss) base (by convert m0 using 1 <;> norm_num) (by convert m1 using 1 <;> norm_num)
 have incl:leftRank .absolute X≤empiricalRank X:=table_mono X (fun y (h:maximum .absolute y<maximum .absolute X)=>show maximum .absolute y≤maximum .absolute X from h.le)
 have H:=MarkedTableMass.lower S {1,2} g u up (fun r=>
     leftRank .upper (selected X r)≤0.9 ∧ empiricalRank (selected X r)≤0.5) (by
   intro r jr gr
   let U:=hits S r
   have mem:U.card=1 ∨ U.card=2:=by simpa only [mem_insert,mem_singleton] using jr
   have par:=good_score (resNoise g r) U S.card Ap gr (uv.trans price) (sh _ (by omega))
   change bounds S.card U.card _ at par
   have h:=MarkedInnerRanks.inner (resNoise g r) U (c:=(S.card:ℝ)/n) Ap vp price (sh _ (by rcases mem with h|h <;> omega))
     (le_trans (by gcongr;exact gr.2) loss') mem (by simpa only [sc] using par) (by convert m2 using 1 <;> norm_num) (by convert m45 using 1 <;> norm_num) (by convert m02 using 1 <;> norm_num) (by convert m0145 using 1 <;> norm_num)
   dsimp only [X];rw [resample];simpa only [U,show (0.50:ℝ)=0.5 by norm_num] using h)
 rw [sc] at H
 have loss0:2*energy g/u≤0.005:=(le_trans (by gcongr;exact gg.2) loss)
 have both:a≤empirical X {y | leftRank .upper y≤0.9 ∧ empiricalRank y≤0.5}:=by
   change a≤freq (fun r=>leftRank .upper (selected X r)≤0.9 ∧ empiricalRank (selected X r)≤0.5);change (55/100:ℝ)<∑j∈({1,2}:Finset ℕ),mass n 1 j at m1;linarith
 have U:=positive_mark X ep eu ap (by linarith) (by linarith:a≤0.9) (by linarith:η/2≤0.9) ur
   (both.trans (table_mono X (fun _ h=>h.1)))
 have V:=absolute_mark X ap (by linarith) (by linarith:a≤leftRank .absolute X)
   (by linarith:0.5<empiricalRank X) (both.trans (table_mono X (fun _ h=>h.2)))
 intro j;cases j with
 | directUpper=>exact U.1
 | calibratedUpper=>exact U.2
 | directAbsolute=>exact V.1
 | prepivotAbsolute=>exact V.2
end
end SelfNormalized.MarkedRejection
#print axioms SelfNormalized.MarkedRejection.all_rules
