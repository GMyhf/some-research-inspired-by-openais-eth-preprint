import Paper7.AlgebraPermissionExposedSourceLocation
import Paper7.AlgebraPermissionExposedSubdivisionBytes

/-! A path endpoint at depth zero reads the true original compressed
variable name. Positive depth uses the actual chronological private
variable register. Both write a signed literal at the same output port. -/
namespace Paper7.PermissionExposedDepthLiteral
open DefinitionalCNF CNFCloning PermissionDiagonalOrder PermissionExposedUsed PermissionExposedCompactRank
  PermissionExposedSourceLocation PermissionExposedWriting PermissionExposedCompactOwner
  WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
open CircuitEncoding.Code
open scoped Classical

def index (V e k depth:Term d):=(V.plus (depth.minus (.constant 1))).plus (k.times e)
def pointer (V old e k depth:ℕ):=if depth=0 then old else V+(depth-1)+k*e
def family (a:Layout d) (V e k depth w src dst cap:Term d) (sign:Bool→Bool):Family d:=
  .branch depth (.constant 0)
    (PermissionExposedPhysicalLiteral.family a.ptr a.rows_ a.bytes_ a.end_ a.vars a.ranks e w src dst cap sign)
    (PermissionExposedRecordWriter.literal w (index V e k depth) src dst cap sign)

theorem compact_lt {n:ℕ} (F:CNF (Fin n)) (i:Fin (total F)):which F i<Fintype.card (Used F):=by
  let e:=(numbering F).symm i
  exact (ids F (tag F e)).isLt

theorem written {n:ℕ} (F:CNF (Fin n)) (three:∀C∈F,C.length≤3) (a:Layout d) (V e k depth w src dst cap:Term d)
    (sign:Bool→Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (h:Ready F a v m) (i:Fin (total F))
    (used:V.eval v=Fintype.card (Used F)) (id_:e.eval v=i.val) (depth_:depth.eval v≤k.eval v)
    (bits:V.eval v+k.eval v*total F≤2^w.eval v) (space:a.end_.eval v≤dst.eval v)
    (room:dst.eval v+1+w.eval v≤cap.eval v):
    Writes (cap.eval v) (dst.eval v) (sign (m (src.eval v))::field (w.eval v) (pointer (V.eval v) (which F i) i.val (k.eval v) (depth.eval v)))
      m (rows 0 m ((family a V e k depth w src dst cap sign).rows v)):=by
  by_cases zero:depth.eval v=0
  · have name:which F i<2^w.eval v:=(compact_lt F i).trans_le (used ▸ (Nat.le_add_right ..).trans bits)
    have run_:=PermissionExposedPhysicalLiteral.written F three m h.known a.ptr a.rows_ a.bytes_ a.end_ a.vars a.ranks e w src dst cap sign v i
      h.ptr h.rows_ h.len h.vars id_ h.ranks h.bank h.cursors h.pointers h.count space room name
    simpa only [family,Family.rows,Term.eval,zero,pointer,ite_true] using run_
  · have value_:(index V e k depth).eval v=V.eval v+(depth.eval v-1)+k.eval v*i.val:=by
      simp only [index,Term.plus,Term.minus,Term.times_value,Term.eval,Bin.eval,id_]
    have hi:=Nat.mul_le_mul_left (k.eval v) i.isLt
    rw [Nat.mul_succ] at hi
    have small:(index V e k depth).eval v<2^w.eval v:=by rw [value_];omega
    have run_:=PermissionExposedRecordWriter.literal_bytes w (index V e k depth) src dst cap sign v m room small
    simpa only [family,Family.rows,Term.eval,if_neg zero,pointer,value_] using run_

#print axioms written
end Paper7.PermissionExposedDepthLiteral
