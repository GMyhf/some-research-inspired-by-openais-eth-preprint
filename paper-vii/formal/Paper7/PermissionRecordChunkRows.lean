import Paper7.PermissionRecordChunkExecution
import Paper7.PermissionFixedPhaseBytes

/-! Canonical MSB pointers and signed literal rows, assembled from
fixed ordinary record writers. Each digit and each sign is charged. -/
namespace Paper7.PermissionRecordChunkRows
open PermissionRecordChunks PermissionFixedPhaseBytes CircuitEncoding.Code
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter
def serial:List (Chunk k)→Chunk k
  | []=>.fill (.constant 0) false | h::t=>.seq h (serial t)
theorem serialized {raw N} (s:List (Chunk k)) (t:List (List Bool)) (v:Fin k→ℕ)
    (all_:List.Forall₂ (fun p xs=>Spells raw N p v xs) s t):Spells raw N (serial s) v t.flatten:=by
  induction all_ with
  | nil=>exact .fill .. 
  | cons h _ ih=>exact .seq h ih

def unary (n:Term k):Chunk k:=.seq (.fill n true) (.fill (.constant 1) false)
def sign (b:Bool):Chunk k:=.fill (.constant 1) b
def literal (w a:Term k) (s:Chunk k):Chunk k:=.seq s (.field w a)
def clause (w:Term k) (l:List (Term k×Chunk k)):Chunk k:=
  .seq (unary (.constant l.length)) (serial (l.map (fun p=>literal w p.1 p.2)))
theorem unary_ {raw N} (n:Term k) (v):Spells raw N (unary n) v (List.replicate (n.eval v) true++[false]):=.seq (.fill ..) (.fill ..)
theorem fixed {raw N} (b:Bool) (v:Fin k→ℕ):Spells raw N (sign b) v [b]:=.fill ..
theorem entry {raw N} (w a:Term k) (s:Chunk k) (v:Fin k→ℕ) (x:ℕ) (b:Bool)
    (name:a.eval v=x) (room:x<2^w.eval v) (bit_:Spells raw N s v [b]):
    Spells raw N (literal w a s) v (b::field (w.eval v) x):=by
  subst x;exact .seq bit_ (.field w a v room)
theorem written {raw N} (w:Term k) (l:List (Term k×Chunk k)) (v:Fin k→ℕ) (C:DefinitionalCNF.Clause ℕ)
    (data_:List.Forall₂ (fun p (z:ℕ×Bool)=>p.1.eval v=z.1 ∧ z.1<2^w.eval v ∧ Spells raw N p.2 v [z.2]) l C):
    Spells raw N (clause w l) v (row (w.eval v) C):=by
  have list_:List.Forall₂ (fun p xs=>Spells raw N p v xs) (l.map (fun t=>literal w t.1 t.2)) (C.map (fun z=>z.2::field (w.eval v) z.1)):=by
    induction data_ with
    | nil=>exact .nil
    | cons h _ ih=>exact .cons (entry _ _ _ _ _ _ h.1 h.2.1 h.2.2) ih
  have first_:=unary_ (raw:=raw) (N:=N) (.constant l.length) v
  change Spells _ _ _ _ (List.replicate l.length true++[false]) at first_
  have head_:List.replicate l.length true++[false]=List.replicate C.length true++[false]:=congrArg (fun n=>List.replicate n true++[false]) data_.length_eq
  rw [head_] at first_
  have second:=serialized _ _ v list_
  exact .seq first_ second
def header (w n r:Term k):Chunk k:=.seq (.seq (unary w) (.field w n)) (.field w r)
theorem heading {raw N} (w n r:Term k) (v:Fin k→ℕ) (ns:n.eval v<2^w.eval v) (rs:r.eval v<2^w.eval v):
    Spells raw N (header w n r) v (PermissionExposedInputFile.header (n.eval v) (r.eval v) (w.eval v)):=
  .seq (.seq (unary_ w v) (.field w n v ns)) (.field w r v rs)
#print axioms written
end Paper7.PermissionRecordChunkRows
