import Paper7.CircuitBlocksBoundarySuccessor
import Paper7.CircuitBlocksBoundaryRankBank
import Paper7.CircuitBlocksBoundarySourceBytes

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def linkFormula (K P S J : Term k):Formula k:=
  let later_:=Formula.any K (binary (· && ·) (whenLT J.up (last k) (.fixed true) (.fixed false)) (cell P.up K.up S.up (last k)))
  binary (· && ·) (cell P K S J) later_

theorem link_yield (K P S J : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→ℕ→Bool) (dst u : ℕ)
    (s:S.eval v<u) (j:J.eval v<K.eval v) (end_:P.eval v+u*K.eval v≤dst) (pins:Board m (P.eval v) u (K.eval v) f):
    (linkFormula K P S J).Yields v m dst (f (S.eval v) (J.eval v) && later (K.eval v) f (S.eval v) (J.eval v)):=by
  apply binary_results
  · exact at_cell P K S J v m dst _ _ _ _ _ f rfl rfl rfl rfl s j end_ pins
  · apply any_results;intro i hi;let e:=CounterCode.Stmt.Emitter.extend v i
    apply binary_results
    · have cmp:=lift_lt J.up (last k) (Formula.fixed true) (.fixed false) (fixed_yields true e m dst) (fixed_yields false e m dst)
      by_cases yes:J.eval v < i <;>simpa only [e,Term.lifted,last_value,yes,if_true,if_false,decide_true,decide_false] using cmp
    · exact at_cell P.up K.up S.up (last k) e m dst _ _ _ _ _ f (Term.lifted ..) (Term.lifted ..) (Term.lifted ..) (last_value ..) s hi end_ pins

def linkGrid (U K P H : Term k):Family k:=storeGrid U K H (linkFormula K.up.up P.up.up (line k) (col k))
theorem links_written (U K P H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (f : ℕ→ℕ→Bool)
    (end_:P.eval v+U.eval v*K.eval v≤H.eval v) (pins:Board m (P.eval v) (U.eval v) (K.eval v) f):
    Frames m (H.eval v) (K.eval v) (U.eval v) (fun s j=>f s j && later (K.eval v) f s j) (rows 0 m ((linkGrid U K P H).rows v)):=by
  apply stored_grid;intro i hi j hj
  simpa only [twice,li,co] using link_yield K.up.up P.up.up (line k) (col k) (inside v i j) m f (H.eval v) (U.eval v)
    (by simpa only [li] using hi) (by simpa only [co,twice] using hj) (by simpa only [twice] using end_) (by simpa only [twice] using pins)

def rankStage (U K P : Term k):Family k:=
  let n:=U.times K;let L:=afterGrid P U K;let A:=afterGrid L U K;let B:=endRank A n
  .seq (linkGrid U K P L) (.seq (rankBook P A n) (rankBook L B n))

structure Ranks (O : Owners w g b) (p : Program (Gate (Fin w)) g) (m : ℤ→Bool) (P L A B : ℕ):Prop where
  pins:Board m P (w+g) b (pinned O p)
  links:Board m L (w+g) b (linked O p)
  pinRank:RankBoard m A ((w+g)*b) (flag O p)
  linkRank:RankBoard m B ((w+g)*b) (Ordinal.flat b (linked O p))

theorem ranked (U K P : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (O : Owners w g b) (p : Program (Gate (Fin w)) g)
    (dim:U.eval v=w+g) (bs:K.eval v=b) (pins:Board m (P.eval v) (w+g) b (pinned O p)):
    let n:=U.times K;let L:=afterGrid P U K;let A:=afterGrid L U K;let B:=endRank A n
    let out:=rows 0 m ((rankStage U K P).rows v)
    Ranks O p out (P.eval v) (L.eval v) (A.eval v) (B.eval v) ∧ agree (L.eval v) out m:=by
  let n:=U.times K;let L:=afterGrid P U K;let A:=afterGrid L U K;let B:=endRank A n
  have nn:n.eval v=(w+g)*b:=by dsimp only [n];rw [Term.times_value,dim,bs]
  have l:L.eval v=P.eval v+(w+g)*b:=by dsimp only [L];rw [after_value,dim,bs]
  have a:A.eval v=L.eval v+(w+g)*b:=by dsimp only [A];rw [after_value,dim,bs]
  have high:B.eval v=A.eval v+(n.eval v+1)*(n.eval v+1):=rank_end .. 
  let m1:=rows 0 m ((linkGrid U K P L).rows v);let m2:=rows 0 m1 ((rankBook P A n).rows v)
  let m3:=rows 0 m2 ((rankBook L B n).rows v)
  obtain ⟨link1,k1⟩:=links_written U K P L v m (pinned O p) (by rw [dim,bs,l]) (by rwa [dim,bs])
  have e1:Board m1 (L.eval v) (w+g) b (linked O p):=by simpa only [bs,dim,linked] using link1
  have p1:=pins.retain (by rw [l]) k1
  obtain ⟨num2,k2⟩:=rank_written P A n v m1 (flag O p) (by rw [nn];exact p1.flat_read) (by rw [nn,←l,a];omega)
  have e2:=e1.retain (by rw [a]) k2
  obtain ⟨num3,k3⟩:=rank_written L B n v m2 (Ordinal.flat b (linked O p)) (by rw [nn];exact e2.flat_read) (by rw [nn,←a,high];omega)
  have nums:RankBoard m3 (A.eval v) (n.eval v) (flag O p):=Board.retain num2 (by rw [high]) k3
  simp only [rankStage,Family.rows,rows_append];change Ranks O p m3 _ _ _ _ ∧ agree _ m3 m
  refine ⟨⟨?_,e2.retain (by rw [←a,high];omega) k3,by rwa [←nn],by rwa [←nn]⟩,?_⟩
  · exact (p1.retain (by rw [←l,a];omega) k2).retain (by rw [←l,high,a];omega) k3
  · intro j hj;change j<L.eval v at hj
    exact (k3 j (by rw [high,a];omega)).trans ((k2 j (by rw [a];omega)).trans (k1 j hj))

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.ranked

