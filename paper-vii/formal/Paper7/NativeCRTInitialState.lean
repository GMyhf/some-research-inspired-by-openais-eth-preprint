import Paper7.NativeCRTGuarded

namespace Paper7.NativeCRTInitialState
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat

theorem parts (mem:ℤ→Bool) (a w M X:ℕ)
    (whole:view mem a (2*w)=NativeCRTMergeFile.file w M X):
    view mem a w=NativeCRTMergeFile.padded w M ∧
      view mem (a+w) w=NativeCRTMergeFile.padded w X:=by
  have h:=view_split mem a (NativeCRTMergeFile.padded w M) (NativeCRTMergeFile.padded w X)
    (by simpa only [NativeCRTMergeFile.padded,List.length_append,List.length_reverse,
      BitStream.low_length,List.length_nil,Nat.add_zero,two_mul] using whole)
  simpa only [NativeCRTMergeFile.padded,List.length_reverse,BitStream.low_length,List.length_nil,Nat.add_zero] using h

def workspace (a w:Term k):Term k:=(a.plus w).plus w
def sourceAt (a w:Term k):Term k:=CircuitLanguages.Preparation.ResidueDigits.limit
  (w.minus (.constant 1)) (.constant 1) (workspace a w)
def family (a w:Term k):Family k:=
  .seq (NativePublicBinary.code (w.minus (.constant 1)) (.constant 1) (workspace a w))
    (.seq (copyTemplate w (sourceAt a w) a) (zeroTemplate w (a.plus w)))

theorem computed (a w:Term k) (v:Fin k→ℕ) (mem:ℤ→Bool) (positive:0<w.eval v):
    let out:=rows 0 mem ((family a w).rows v)
    view out (a.eval v) (2*w.eval v)=NativeCRTMergeFile.file (w.eval v) 1 0 ∧
      ∀j:ℕ,j<a.eval v→ out j=mem j:=by
  let m1:=rows 0 mem ((NativePublicBinary.code (w.minus (.constant 1)) (.constant 1) (workspace a w)).rows v)
  let m2:=rows 0 m1 (copyRows (w.eval v) ((sourceAt a w).eval v) (a.eval v))
  let m3:=rows 0 m2 (zeroRows (w.eval v) (a.eval v+w.eval v))
  have pred:(w.minus (.constant 1)).eval v+1=w.eval v:=by change w.eval v-1+1=w.eval v;omega
  have one:=NativePublicBinary.generated (w.minus (.constant 1)) (.constant 1) (workspace a w) v mem
  rw [pred] at one
  have space:=CircuitLanguages.Preparation.ResidueDigits.space
    (w.minus (.constant 1)) (.constant 1) (workspace a w) v
  have work_:(workspace a w).eval v=a.eval v+w.eval v+w.eval v:=rfl
  have high:(workspace a w).eval v<(sourceAt a w).eval v:=space.2
  have M2:view m2 (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) 1:=
    (copy_value _ _ _ m1 (Or.inr (by omega))).trans one.1
  have old2:∀j:ℕ,j<a.eval v→ m2 j=mem j:=by
    intro j hj
    exact (copy_other _ _ _ j m1 (Or.inl hj)).trans (one.2 j (by omega))
  have M3:view m3 (a.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) 1:=
    (below_view m2 m3 (a.eval v+w.eval v) _ _ (fun j hj=>map_old _ _ _ _ _ m2 j hj) le_rfl).trans M2
  have X3:view m3 (a.eval v+w.eval v) (w.eval v)=NativeCRTMergeFile.padded (w.eval v) 0:=by
    have zero:=zero_value (w.eval v) (a.eval v+w.eval v) m2
    simpa only [NativeCRTMergeFile.padded,low_zero,List.reverse_replicate] using zero
  dsimp only
  simp only [family,Family.rows,rows_append,copy_template,zero_template,Term.plus,Term.eval,Bin.eval]
  constructor
  · rw [two_mul,view_append,M3,X3]
    rfl
  · intro j hj
    exact (map_old _ _ _ _ _ m2 j (by omega)).trans (old2 j hj)

end Paper7.NativeCRTInitialState
#print axioms Paper7.NativeCRTInitialState.computed
