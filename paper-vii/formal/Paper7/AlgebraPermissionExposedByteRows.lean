import Paper7.AlgebraPermissionExposedSentinel

/-! A small source record may write several Boolean functions of the
same pair of original bytes. The two read cells remain before every
write in the record. -/
namespace Paper7.PermissionExposedByteRows
open PermissionExposedWriting NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

def write (a b dst:Term d):(List (Bool→Bool→Bool))→Family d
  | []=>.empty
  | f::fs=>.seq (gateTemplate a b dst f) (write a b (dst.plus (.constant 1)) fs)

theorem bit_ (a b dst:Term d) (f:Bool→Bool→Bool) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ):
    Writes cap (dst.eval v) [f (m (a.eval v)) (m (b.eval v))] m (rows 0 m ((gateTemplate a b dst f).rows v)):=by
  constructor
  · change [writeRow 0 m (gate _ _ _ f) (dst.eval v)]=_;rw [gate_value,if_pos rfl]
  · intro j _ outside;change writeRow 0 m (gate _ _ _ f) j=m j
    simp only [List.length_cons,List.length_nil] at outside
    rw [gate_value,if_neg (by omega)]

theorem written (fs:List (Bool→Bool→Bool)) (a b dst:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (cap:ℕ)
    (left:a.eval v<dst.eval v) (right:b.eval v<dst.eval v) (room:dst.eval v+fs.length≤cap):
    Writes cap (dst.eval v) (fs.map (fun f=>f (m (a.eval v)) (m (b.eval v)))) m (rows 0 m ((write a b dst fs).rows v)):=by
  induction fs generalizing dst m with
  | nil=>exact empty .. 
  | cons f fs ih=>
    let mid:=rows 0 m ((gateTemplate a b dst f).rows v)
    have h:=bit_ a b dst f v m cap
    simp only [List.length_cons] at room
    have lhs:mid (a.eval v)=m (a.eval v):=h.2 _ (by omega) (Or.inl left)
    have rhs:mid (b.eval v)=m (b.eval v):=h.2 _ (by omega) (Or.inl right)
    have out:=ih (dst.plus (.constant 1)) mid (by change _<dst.eval v+1;omega) (by change _<dst.eval v+1;omega)
      (by change dst.eval v+1+_≤_;omega)
    rw [lhs,rhs] at out
    change Writes _ _ ([_]++_) _ _
    apply PermissionExposedWriting.append _ _ [_] _ m mid _ (by change dst.eval v+1≤_;omega) h
    simpa only [write,Family.rows,rows_append,mid] using out

#print axioms written
end Paper7.PermissionExposedByteRows
