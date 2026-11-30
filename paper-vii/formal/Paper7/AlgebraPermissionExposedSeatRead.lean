import Paper7.AlgebraPermissionExposedSeatNames

/-! Decode any physical seat from the exact published byte record,
including the two ends of each positive singleton in the signed file. -/
namespace Paper7.PermissionExposedSeatRead
open CircuitEncoding.Code PermissionBareRecordTable DefinitionalCNF CNFCloning
  PermissionExposedGeometry PermissionExposedNativeHost PermissionExposedNativeSlots PermissionExposedNativeHostWidth
  PermissionBarePortNumber PermissionBareSegmentAddress PermissionBareVacantProgram PermissionBarePortLookup
  PermissionBareLayoutContinuation WordSimulation.MultiTape CounterCode.Stmt.Emitter
open scoped Classical

theorem split (w:ℕ) (f:ℕ→ℕ) (i n:ℕ) (hi:i<n):
    ∃suffix,fields w f n=fields w f i++(field w (f i)++suffix):=by
  obtain ⟨k,h⟩:=Nat.exists_eq_add_of_le (show i+1≤n from hi)
  rw [h];refine ⟨((List.range k).map (i+1+·)).flatMap (fun j=>field w (f j)),?_⟩
  have rs:List.range (i+1+k)=List.range (i+1)++(List.range k).map (i+1+·):=List.range_add
  unfold PermissionBareRecordTable.fields;rw [rs,List.range_succ,List.flatMap_append,List.flatMap_append,List.flatMap_singleton,List.append_assoc]

variable {n:ℕ} (G:CNF (Fin n)) (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
local notation "K" => PermissionDiagonalOrder.total G

theorem decoded (p:Port K (holes G)):
    let w:=width_.eval (env G);let i:=(enumerated _ _ p).val
    ∃suffix,readNumber w ((record G small three).drop (i*w))=some (addr (layout G small three p),suffix):=by
  let w:=width_.eval (env G);let i:=(enumerated _ _ p).val
  let a:=address G small three
  have hi:i<PermissionBarePortNumber.total K (holes G):=(enumerated _ _ p).isLt
  obtain ⟨suffix,table⟩:=split w a i _ hi
  obtain ⟨_,q,r,_,_⟩:=PermissionBareVacantProgram.fields G
  have size:=(PermissionBareRecordState.sizes (env G)).2.1
  change bins.eval (env G)=64^(k G) at q
  change slots.eval (env G)=PermissionExposedFirstFit.reserveCount (k G) (b G) at r
  rw [q,r,←DNNF.Explicit.NativeLayout.full_count] at size
  have full:rows_.eval (env G)=4*(64^(k G+2)*64^(k G+2)*PermissionExposedFirstFit.reserveCount (k G) (b G)):=by
    rw [rows_,Term.times_value,size];rfl
  have fit:addr (layout G small three p)<2^w:=
    ((PermissionBareWholeFile.addr_lt _).trans_eq full.symm).trans_le (PermissionExposedNativeHostWidth.fits G three)
  dsimp only;refine ⟨suffix,?_⟩
  change readNumber w ((fields w a _).drop (i*w))=_
  rw [table,←field_count w a i,List.drop_left]
  rw [show a i=addr (layout G small three p) from named G small three p];exact read_field _ _ fit suffix

#print axioms decoded
end Paper7.PermissionExposedSeatRead
