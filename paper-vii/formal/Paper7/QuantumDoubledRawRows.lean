import Paper7.QuantumDoubledAddresses

/-! The complete D1 byte order is two original internal layers,
followed by two increasing-wire-order lists of actual free outputs.
Each auxiliary equality vertex is shared only by its two real edges. -/
noncomputable section
namespace Paper7.QuantumDoubledNames
open QuantumGates QuantumFrontier QuantumCircuit QuantumNetwork QuantumRawEdgeRows
open PermissionExposedCompactRank NativePhysicalSlots.File NativeGraphTrial
def entry (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):ℕ→List Bool:=
  edgeRow (endpoints (Lname gs x z J) (Rname gs x z J)) (fun _=>false) (fun _=>false)
def fields (V B a b:ℕ):=CircuitEncoding.Code.field V.size a++(CircuitEncoding.Code.field B.size b++[false,false])
theorem spelling (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (i:Fin (span gs J)):
    entry gs x z J i.val=fields (Lcount gs x z J) (Rcount gs x z) (Lname gs x z J i).val (Rname gs x z J i).val:=by
  simp only [entry,fields,edgeRow,edgeIndex,bitAt,dif_pos i.isLt,Bool.false_eq_true,↓reduceIte,endpoints]
theorem actual_old (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Bool) (e:Fin (base gs)):
    let v:=nodes gs;let f:=opens gs J;let b:=offset s v
    entry gs x z J (offset s (base gs)+e.val)=fields (v+v+f) (v+v) (b+(endpoint gs x z true e).val) (b+(endpoint gs x z false e).val):=by
  dsimp only;rw [←shift_old gs J s e,spelling,(old_ gs x z J s e).1,(old_ gs x z J s e).2,Lcount,Rcount]
  simp only [count_]
theorem actual_end (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)) (s:Bool) (i:OpenWire gs J):
    let v:=nodes gs;let f:=opens gs J;let p:=rank (flag gs J) i.val.val
    entry gs x z J (base gs+base gs+offset s f+p)=fields (v+v+f) (v+v) (v+v+p) (offset s v+(3*stages gs+i.val.val)):=by
  dsimp only;rw [←shift_final gs J s i,spelling,(final_ gs x z J s i).1,(final_ gs x z J s i).2,Lcount,Rcount]
  simp only [count_]
theorem scan (p:ℕ→Bool) (n:ℕ) (f:ℕ→List A):
    (List.range n).flatMap (fun j=>if p j then f (rank p j) else [])=(List.range (rank p n)).flatMap f:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,ih,step];cases h:p n <;>simp [List.range_succ]
def oldRows (g:ℕ) (s:Bool) (f:ℕ→List Bool):=(List.range g).flatMap (fun j=>f (offset s g+j))
def finalRows (gs:List (Gate n)) (J:Finset (Fin n)) (s:Bool) (f:ℕ→List Bool):=(List.range n).flatMap (fun j=>
  if flag gs J j then f (base gs+base gs+offset s (opens gs J)+rank (flag gs J) j) else [])
theorem whole (gs:List (Gate n)) (x z:Basis n) (J:Finset (Fin n)):
    let f:=entry gs x z J;let E:=base gs
    rawEdges (Lname gs x z J) (Rname gs x z J) (fun _=>false) (fun _=>false)=
      oldRows E false f++oldRows E true f++(finalRows gs J false f++finalRows gs J true f):=by
  let f:=entry gs x z J;let E:=base gs;let K:=opens gs J
  change (List.range ((E+E)+(K+K))).flatMap f=_
  have end_ (s:Bool):finalRows gs J s f=(List.range K).flatMap (fun j=>f (E+E+offset s K+j)):=scan (flag gs J) n (fun j=>f (E+E+offset s K+j))
  rw [end_,end_]
  conv_lhs=>rw [List.range_add,List.flatMap_append,List.flatMap_map,List.range_add,List.flatMap_append,List.flatMap_map]
  rw [show (List.range (K+K))=List.range K++(List.range K).map (K+·) from List.range_add,List.flatMap_append,List.flatMap_map]
  simp only [oldRows,offset,Bool.false_eq_true,↓reduceIte,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  rfl
#print axioms whole
end Paper7.QuantumDoubledNames
end
