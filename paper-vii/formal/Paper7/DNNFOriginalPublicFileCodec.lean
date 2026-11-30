import Paper7.DNNFOriginalPublicFileChunks

/-! The padded section representation compacts to the original size
header, each predecessor-width gate and the final root word. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
open BitStream OrdinaryFile OrdinaryFile.Writer

theorem low_list (w x : ℕ):(List.range w).map (fun j=>x.testBit j)=digits w x:=by
  apply List.ext_getElem <;> simp [digits]

theorem unary_list (w : ℕ) (xs : Tape):unary w xs=List.replicate w true++false::xs:=by
  induction w with | zero=>rfl | succ w ih=>rw [unary,List.replicate_succ,ih,List.cons_append]

theorem head_word (g K : ℕ) (h:g<K):
    (row K (heading g)).filterMap select=header.bits g:=by
  have width:addressWidth (g+1)≤K:=(addr_linear _).trans h
  have one_ : 1≤K:=Nat.zero_lt_of_lt h
  rw [row_payload _ _ (fun z=>by cases z <;> first | exact width | exact one_ | exact Nat.zero_le _)]
  change _=unary (addressWidth (g+1)) (low (addressWidth (g+1)) g [])
  rw [unary_list,←digits_low,List.append_nil]
  simp [sections,heading,Chunk.payload,one,empty,low_list]

theorem tail_word (g root K : ℕ) (h:g<K):
    (row K (ending g root)).filterMap select=digits (addressWidth g) root:=by
  have width:addressWidth g≤K:=(addr_linear _).trans h.le
  rw [row_payload _ _ (fun z=>by cases z <;> first | exact width | exact Nat.zero_le _)]
  simp [sections,ending,Chunk.payload,empty,low_list]

theorem gate_word (e : V≃Fin m) (z : Gate V (Fin i)) (K : ℕ)
    (pos:0<K) (a:addressWidth m≤K) (width:addressWidth i≤K) (tail:Tape):
    (row K (record e z)).filterMap select++tail=(gate ((address m).via e) i).put z tail:=by
  rw [row_payload _ _ (fun s=>by cases s <;> first | exact pos | exact a | exact width)]
  cases z with
  | const b=>simp [sections,record,Chunk.payload,one,gatePins];rfl
  | lit x b=>
    simp [sections,record,Chunk.payload,one,gatePins,nameNumber,low_list]
    change true::false::(_++b::tail)=true::false::low (addressWidth m) (e x).val (b::tail)
    rw [digits_low]
  | branch op f=>
    simp [sections,record,Chunk.payload,one,gatePins,childNumber,low_list]
    change true::true::op::(_++(_++tail))=true::true::op::low (addressWidth i) (f false).val (low (addressWidth i) (f true).val tail)
    rw [digits_low,digits_low]

def rowsAt (e : V≃Fin m) (D : DAG V g) (t : ℕ):Section→Chunk:=
  if t=0 then heading g else if inside:t-1<g then record e (D.node ⟨t-1,inside⟩) else ending g D.root.val
def packetFile (K : ℕ) (e : V≃Fin m) (D : DAG V g):=
  (List.range (g+2)).flatMap (fun t=>row K (rowsAt e D t))

theorem index_order (g : ℕ):List.range (g+2)=[0]++(List.finRange g).map (fun i=>i.val+1)++[g+1]:=by
  apply List.ext_getElem
  · simp
  · intro j hj _
    rw [List.getElem_range];cases j with
    | zero=>rfl
    | succ j=>
      have enough:j<g+1:=by simp only [List.length_range] at hj;omega
      change j+1=(((List.finRange g).map (fun i=>i.val+1))++[g+1])[j]'(by simpa using enough)
      by_cases h:j<g
      · rw [List.getElem_append_left (by simpa using h),List.getElem_map,List.getElem_finRange];rfl
      · have eq:j=g:=by simp at hj;omega
        subst j
        rw [List.getElem_append_right (by simp)]
        simp

theorem packets_in_order (K : ℕ) (e : V≃Fin m) (D : DAG V g):
    packetFile K e D=row K (heading g)++(List.finRange g).flatMap (fun i=>row K (record e (D.node i)))++row K (ending g D.root.val):=by
  unfold packetFile
  rw [index_order]
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.flatMap_map]
  simp [rowsAt]

theorem records_word (K : ℕ) (e : V≃Fin m) (n : ℕ) (D : Rows V n) (gateSize:n<K) (width:addressWidth m≤K) (tail:Tape):
    ((List.finRange n).flatMap (fun i=>row K (record e (D i)))).filterMap select++tail=(records ((address m).via e) n).put D tail:=by
  induction n generalizing tail with
  | zero=>rfl
  | succ n ih=>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.filterMap_append,List.append_assoc,gate_word e _ K (Nat.zero_lt_of_lt gateSize) width ((addr_linear _).trans (by omega))]
    exact ih (fun i=>D i.castSucc) (by omega) _

theorem codec (K : ℕ) (e : V≃Fin m) (D : DAG V g) (small:g<K) (width:addressWidth m≤K):
    (packetFile K e D).filterMap select=(file ((address m).via e)).bits ⟨g,D⟩:=by
  rw [packets_in_order,List.filterMap_append,List.filterMap_append,head_word _ _ small,tail_word _ _ _ small,List.append_assoc,
    records_word K e g D.node small width,header_append]
  change header.put g ((records _ g).put D.node (digits _ D.root.val))=header.put g ((records _ g).put D.node (low _ D.root.val []))
  rw [←digits_low,List.append_nil]

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.GateSource.Output.codec
