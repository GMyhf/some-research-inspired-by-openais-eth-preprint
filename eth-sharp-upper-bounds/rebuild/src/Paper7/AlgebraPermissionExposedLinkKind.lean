import Paper7.AlgebraPermissionExposedLinkWriter

namespace Paper7.PermissionExposedLinkKind
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner
  PermissionExposedSubdivisionBytes PermissionExposedDepthLiteral PermissionExposedPathLetters
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open scoped Classical

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V e x y z j w dst cap:Term d)
    (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (i:Fin (total F))
    (used:V.eval v=Fintype.card (Used F)) (id_:e.eval v=i.val) (on_:j.eval v<(lengthT x y z).eval v)
    (bits:V.eval v+(lengthT x y z).eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v) (room:dst.eval v+2*w.eval v+5≤cap.eval v):
    let k:=(lengthT x y z).eval v
    Writes (cap.eval v) (dst.eval v) (two (w.eval v) (left_ (V.eval v) (which F i) i.val k (j.eval v))
      (right_ (V.eval v) i.val k (j.eval v)) (kind (x.eval v) (y.eval v) (j.eval v))) m
      (rows 0 m ((PermissionExposedLinkWriter.program a V e x y z j w dst cap).rows v)):=by
  dsimp only
  rw [PermissionExposedLinkWriter.program,PermissionExposedPathLetters.printed]
  exact PermissionExposedLinkWriter.bytes F three a V e (lengthT x y z) j w dst cap _ v m h i used id_ on_ bits space room
#print axioms written
end Paper7.PermissionExposedLinkKind
