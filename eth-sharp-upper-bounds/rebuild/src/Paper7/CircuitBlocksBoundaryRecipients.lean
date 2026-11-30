import Paper7.CircuitBlocksBoundaryArrays
import Paper7.CircuitBlocksBoundaryOwnersFile

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open QuadraticVerifier.RankReduction.Physical.GateQueries.BarePolicy
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Formula Interpreter Flat
open DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource

def foreignBit (w g : ℕ) (own used : ℕ→ℕ→Bool) (s b : ℕ):Bool:=
  !own s b && (List.range g).any (fun i=>own (w+i) b && used i s)
def realOwner (O : Owners w g b) (i j : ℕ):Bool:=decide (ownerName O i=j)

theorem foreign_correct (O : Owners w g b) (p : Program (Gate (Fin w)) g) (s : Signal w g) (j : Fin b):
    foreignBit w g (realOwner O) (valueAt p) (addr s) j.val=consumer O p s j:=by
  apply Bool.eq_iff_iff.mpr
  rw [foreignBit,Bool.and_eq_true,consuming]
  have home:realOwner O (addr s) j.val=decide (producer O s=j):=by simp only [realOwner,name_at,Fin.val_inj]
  rw [home,Bool.not_eq_true',decide_eq_false_iff_not,List.any_eq_true]
  apply and_congr_right;intro _
  constructor
  · rintro ⟨i,hi,ok⟩;let I:Fin g:=⟨i,List.mem_range.mp hi⟩
    have gate:ownerName O (w+i)=(O.gate I).val:=name_at O (.inr I)
    simp only [Bool.and_eq_true,realOwner,gate,Fin.val_inj,decide_eq_true_eq] at ok
    exact ⟨I,ok.1,(intended p I s).symm.trans ok.2⟩
  · rintro ⟨i,own,hit⟩;refine ⟨i.val,List.mem_range.mpr i.isLt,?_⟩
    have name:ownerName O (w+i.val)=(O.gate i).val:=name_at O (.inr i)
    simp only [Bool.and_eq_true,realOwner,name,decide_eq_true_eq,intended,own,hit,and_self]

def foreignFormula (W G K U O D S J : Term k):Formula k:=
  let h:=last k
  let atHome:=cell O K S J
  let uses:=cell D.up U.up h S.up
  let inBlock:=cell O.up K.up (W.up.plus h) J.up
  binary (fun x y=>!x && y) atHome (Formula.any G (binary (· && ·) inBlock uses))

theorem foreign_value (W G K U O D S J : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (dst : ℕ)
    (own used : ℕ→ℕ→Bool) (sum_:U.eval v=W.eval v+G.eval v) (s:S.eval v<U.eval v) (j:J.eval v<K.eval v)
    (ownSpace:O.eval v+U.eval v*K.eval v≤dst) (useSpace:D.eval v+G.eval v*U.eval v≤dst)
    (owners:Board m (O.eval v) (U.eval v) (K.eval v) own) (drives:Board m (D.eval v) (G.eval v) (U.eval v) used):
    (foreignFormula W G K U O D S J).Yields v m dst (foreignBit (W.eval v) (G.eval v) own used (S.eval v) (J.eval v)):=by
  apply binary_results
  · exact at_cell O K S J v m dst _ _ _ _ _ own rfl rfl rfl rfl s j ownSpace owners
  · apply any_results;intro i hi
    let u:=CounterCode.Stmt.Emitter.extend v i
    have pin:(W.up.plus (last k)).eval u=W.eval v+i:=by change W.up.eval u+(last k).eval u=_;rw [Term.lifted,last_value]
    apply binary_results
    · exact at_cell O.up K.up (W.up.plus (last k)) J.up u m dst _ _ _ _ _ own (Term.lifted ..) (Term.lifted ..) pin (Term.lifted ..)
        (by omega) j ownSpace owners
    · exact at_cell D.up U.up (last k) S.up u m dst _ _ _ _ _ used (Term.lifted ..) (Term.lifted ..) (last_value ..) (Term.lifted ..) hi s useSpace drives

def recipients (W G K U O D H : Term k):Family k:=
  storeGrid U K H (foreignFormula W.up.up G.up.up K.up.up U.up.up O.up.up D.up.up (line k) (col k))

theorem recipients_written (W G K U O D H : Term k) (v : Fin k→ℕ) (m : ℤ→Bool)
    (own used : ℕ→ℕ→Bool) (sum_:U.eval v=W.eval v+G.eval v)
    (ownSpace:O.eval v+U.eval v*K.eval v≤H.eval v) (useSpace:D.eval v+G.eval v*U.eval v≤H.eval v)
    (owners:Board m (O.eval v) (U.eval v) (K.eval v) own) (drives:Board m (D.eval v) (G.eval v) (U.eval v) used):
    Frames m (H.eval v) (K.eval v) (U.eval v) (foreignBit (W.eval v) (G.eval v) own used)
       (rows 0 m ((recipients W G K U O D H).rows v)):=by
  apply stored_grid;intro i hi j hj
  simpa only [twice,li,co] using foreign_value W.up.up G.up.up K.up.up U.up.up O.up.up D.up.up (line k) (col k) (inside v i j) m
    (H.eval v) own used (by simpa only [twice] using sum_) (by simpa only [twice,li] using hi) (by simpa only [twice,co] using hj)
    (by simpa only [twice] using ownSpace) (by simpa only [twice] using useSpace)
    (by simpa only [twice] using owners) (by simpa only [twice] using drives)

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.recipients_written

