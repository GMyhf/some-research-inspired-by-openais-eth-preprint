import Paper7.CircuitBlocksBoundaryOperands
import Paper7.QuadraticVerifierPhysicalGateSource

namespace Paper7.CircuitBlocks.Boundary.Source
open SharedCircuit TruthCNF CircuitEncoding NativeBinary CircuitLanguages.Preparation
open QuadraticVerifier.RankReduction.Physical.GateQueries
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def unrank (z : Fin (w+g)):Signal w g:=if h:z.val<w then .inl ⟨z.val,h⟩ else .inr ⟨z.val-w,by have:=z.isLt;omega⟩
theorem addr_unrank (z : Fin (w+g)):addr (unrank z)=z.val:=by
  unfold unrank;split
  · rfl
  · change w+(z.val-w)=z.val;omega
theorem unrank_addr (s : Signal w g):unrank ⟨addr s,addr_lt s⟩=s:=by
  cases s with
  | inl i=>change (if h:i.val<w then _ else _)=_;rw [dif_pos i.isLt];rfl
  | inr i=>
    change (if h:w+i.val<w then _ else _)=_;rw [dif_neg (by omega)]
    apply congrArg Sum.inr;apply Fin.ext;change w+i.val-w=i.val;omega

def ownerName (O : Owners w g b) (i : ℕ):ℕ:=if h:i<w+g then (producer O (unrank ⟨i,h⟩)).val else 0
theorem name_at (O : Owners w g b) (s : Signal w g):ownerName O (addr s)=(producer O s).val:=by
  rw [ownerName,dif_pos (addr_lt s),unrank_addr]

def sourceFile (O : Owners w g b) (p : Program (Gate (Fin w)) g) (o : Fin g):List Bool:=
  Code.write (circuit p o)++fields (Code.width w g) (ownerName O) (w+g)

theorem source_shape (O : Owners w g b) (p : Program (Gate (Fin w)) g) (o : Fin g)
    (room:b≤2^Code.width w g):
    let W:=Code.width w g;let m:=memory (sourceFile O p o)
    view m (header w g) (g*(6+2*W))=Code.block W (table p (fun _=>none)) ∧
      ExplicitAddress.numeric m (header w g+g*(6+2*W)) W=w+o.val ∧
      (∀i<w+g,ExplicitAddress.numeric m (bytes w g+i*W) W=ownerName O i) ∧
      (sourceFile O p o).length=bytes w g+(w+g)*W:=by
  let W:=Code.width w g;let C:=circuit p o;let m:=memory (sourceFile O p o)
  let h:=List.replicate W true++[false]++Code.field W w++Code.field W g
  have head_:h.length=header w g:=by simp [h,header,Code.field_length,W];omega
  have book:(Code.write C).length=bytes w g:=Code.size C
  have full_:view m 0 (sourceFile O p o).length=sourceFile O p o:=memory_view _
  obtain ⟨base,tail_⟩:=view_split m 0 (Code.write C) _ full_
  rw [Nat.zero_add,book,fields_length] at tail_
  have spelling:Code.write C=h++(Code.block W C.table++Code.field W (Code.address C.output)):=by simp [C,h,W,circuit,Code.write,List.append_assoc]
  rw [spelling] at base
  obtain ⟨_,end_⟩:=view_split m 0 h _ base
  rw [Nat.zero_add,head_] at end_
  obtain ⟨table_,out⟩:=view_split m (header w g) _ _ end_
  rw [Code.block_length] at table_;rw [Code.block_length,Code.field_length] at out
  refine ⟨table_,ExplicitFile.numeric_field _ _ _ _ out ?_,?_,?_⟩
  · have cap:=Code.room w g;change w+o.val<2^W;change w+g+2<2^W at cap;have:=o.isLt;omega
  · intro i hi;apply ExplicitFile.numeric_field _ _ _ _ (field_slices W (ownerName O) (w+g) m (bytes w g) tail_ i hi)
    rw [ownerName,dif_pos hi];exact (producer O (unrank ⟨i,hi⟩)).isLt.trans_le room
  · change (Code.write C++fields W (ownerName O) (w+g)).length=_;rw [List.length_append,book,fields_length]

theorem owner_matrix (N B K A H : Term k) (v : Fin k→ℕ) (p : Program (Gate (Fin w)) g) (o : Fin g) (O : Owners w g b)
    (room:b≤2^Code.width w g) (dim:N.eval v=w+g) (bits:B.eval v=Code.width w g)
    (count:K.eval v=b) (start:A.eval v=bytes w g) (space:(sourceFile O p o).length≤H.eval v):
    let m:=memory (sourceFile O p o);let out:=rows 0 m ((matrix N K B A H).rows v)
    (∀s : Signal w g,∀j:Fin b,out (H.eval v+addr s*b+j.val:ℕ)=decide (producer O s=j)) ∧ agree (H.eval v) out m:=by
  obtain ⟨_,_,names,len⟩:=source_shape O p o room
  let m:=memory (sourceFile O p o)
  have actual:=matrix_values N K B A H v m (ownerName O) (by rw [start,dim,bits,←len];exact space)
    (by intro i hi;rw [start,bits];apply names;simpa only [dim] using hi)
  refine ⟨?_,actual.2⟩
  intro s j
  have row:=actual.1 (addr s) (by rw [dim];exact addr_lt s) j.val (by rw [count];exact j.isLt)
  simpa only [count,name_at,Fin.val_inj] using row

end Paper7.CircuitBlocks.Boundary.Source
#print axioms Paper7.CircuitBlocks.Boundary.Source.owner_matrix

