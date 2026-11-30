import Paper7.AlgebraPermissionExposedRecordScan
import Paper7.AlgebraPermissionExposedParameterField
import Paper7.NativeFieldChoice
import Paper7.PermissionBareRecordRelation

/-! A compositional emitter for contiguous canonical records. A field
can select any bounded loop parameter from the real immutable input.
Output storage and selected field widths are explicit in every loop. -/
namespace Paper7.PermissionRecordChunks
open WordSimulation.MultiTape CounterCode.Stmt.Emitter Public Interpreter Flat NativeBinary
open PermissionExposedWriting PermissionExposedWriteLoop CircuitEncoding.Code
inductive Chunk : ℕ→Type where
  | fill (n:Term k) (b:Bool):Chunk k
  | bit (a:Term k) (f:Bool→Bool):Chunk k
  | field (w x:Term k):Chunk k
  | seq (p q:Chunk k):Chunk k
  | each (n block:Term k) (p:Chunk (k+1)):Chunk k
  | pick (predWidth bound src block:Term k) (p:Chunk (k+1)):Chunk k

def width_:{k:ℕ}→Chunk k→Term k
  | _,.fill n _=>n | _,.bit ..=>.constant 1 | _,.field w _=>w
  | _,.seq p q=>(width_ p).plus (width_ q) | _,.each n b _=>n.times b | _,.pick _ _ _ b _=>b

def position (dst block:Term k):Term (k+1):=dst.up.plus (index.times block.up)
def render:{k:ℕ}→Chunk k→Term k→Term k→Family k
  | _,.fill n b,a,_=>repeat_ n a b
  | _,.bit j f,a,_=>single j a f
  | _,.field w x,a,c=>PermissionExposedWriteField.write w x a c
  | _,.seq p q,a,c=>.seq (render p a c) (render q (a.plus (width_ p)) c)
  | _,.each n b p,a,c=>.each n (render p (position a b) c.up)
  | _,.pick s N f _ p,a,c=>NativeFieldChoice.code (render p a.up c.up) s N f c

inductive Spells (raw:ℤ→Bool) (N:ℕ):{k:ℕ}→Chunk k→(Fin k→ℕ)→List Bool→Prop where
  | fill (n:Term k) (b:Bool) (v):Spells raw N (.fill n b) v (List.replicate (n.eval v) b)
  | bit (a:Term k) (f:Bool→Bool) (v) (inside:a.eval v<N):Spells raw N (.bit a f) v [f (raw (a.eval v))]
  | field (w x:Term k) (v) (fits:x.eval v<2^w.eval v):Spells raw N (.field w x) v (field (w.eval v) (x.eval v))
  | seq {p q:Chunk k} {v xs ys} (l:Spells raw N p v xs) (r:Spells raw N q v ys):Spells raw N (.seq p q) v (xs++ys)
  | each (n b:Term k) (p:Chunk (k+1)) (v) (f:ℕ→List Bool) (h:∀i<n.eval v,Spells raw N p (extend v i) (f i))
      (size:∀i<n.eval v,(f i).length=b.eval v):Spells raw N (.each n b p) v (tape f (n.eval v))
  | pick (s n a b:Term k) (p:Chunk (k+1)) (v) (x:ℕ) {xs:List Bool}
      (space:a.eval v+(s.eval v+1)≤N) (width:n.eval v≤2^(s.eval v+1)) (small:x<n.eval v)
      (bytes:view raw (a.eval v) (s.eval v+1)=field (s.eval v+1) x)
      (body:Spells raw N p (extend v x) xs) (size:xs.length=b.eval v):Spells raw N (.pick s n a b p) v xs

theorem length_ {raw N} {p:Chunk k} {v xs} (h:Spells raw N p v xs):xs.length=(width_ p).eval v:=by
  induction h with
  | fill=>exact List.length_replicate
  | bit=>rfl
  | field=>exact field_length ..
  | seq l r a b=>rw [List.length_append,a,b];rfl
  | each n b p v f h len _=>exact (PermissionExposedRecordScan.tlen f _ _ len).trans (Term.times_value ..).symm
  | pick _ _ _ _ _ _ _ _ _ _ _ _ len _=>exact len

#print axioms length_
end Paper7.PermissionRecordChunks
