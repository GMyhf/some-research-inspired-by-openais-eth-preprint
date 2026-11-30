import Paper7.CircuitLanguageExplicitEvaluation
import Paper7.CircuitLanguageExplicitCandidate
import Paper7.CircuitLanguageResidueEvidence

/-! Byte-for-byte loading of the original explicitly listed circuit
at the front of the actual verifier pair. The last segment is the
complete witness, including every possible padding bit. -/
namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding NativeBinary ResidueSegments

def fileParts (C : Circuit (Fin w)) (aux : List Bool):List (List Bool):=
  let B:=Code.width w C.gates
  [Fields.unary (layout (shape C)).size,Fields.unary w,Fields.unary B,Code.field B w,Code.field B C.gates,
   Code.block B C.table,Code.field B (Code.address C.output),aux]

theorem spelling (C : Circuit (Fin w)) (aux : List Bool):(fileParts C aux).flatten=bytes (word C) aux:=by
  rw [bytes,word_length]
  simp only [fileParts,word,Code.write,Fields.unary,List.flatten_cons,List.flatten_nil,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append]

theorem fields (C : Circuit (Fin w)) (aux : List Bool):
    let s:=shape C
    let l:=layout s
    let m:=tape (word C) aux
    ResidueHeaders.Header m 0 l.size ∧ ResidueHeaders.Header m l.pins w ∧ ResidueHeaders.Header m l.tag s.B ∧
    view m l.inputs s.B=Code.field s.B w ∧ view m l.gates s.B=Code.field s.B C.gates ∧
    view m l.table (C.gates*(6+2*s.B))=Code.block s.B C.table ∧
    view m l.out s.B=Code.field s.B (Code.address C.output) ∧ view m l.assignment aux.length=aux:=by
  let m:=tape (word C) aux
  let xs:=fileParts C aux
  have in_:view m 0 xs.flatten.length=xs.flatten:=by rw [show xs.flatten=bytes (word C) aux from spelling ..];exact full .. 
  have eq:=separated m 0 xs in_
  simp only [xs,fileParts,List.map_cons,List.map_nil,unary_length,Code.field_length,Code.block_length,parts,Nat.zero_add,
    List.cons.injEq,and_true] at eq
  exact eq

theorem unique_header (m : ℤ→Bool) (p a b : ℕ) (x : ResidueHeaders.Header m p a) (y : ResidueHeaders.Header m p b) : a=b:=by
  obtain ⟨ones,zero_⟩:=(ResidueHeaders.spec ..).mp x
  obtain ⟨ones',zero'⟩:=(ResidueHeaders.spec ..).mp y
  rcases lt_trichotomy a b with lt|eq|lt
  · have bad:=(ones' a lt).symm.trans zero_;contradiction
  · exact eq
  · have bad:=(ones b lt).symm.trans zero';contradiction

theorem numeric_field (m : ℤ→Bool) (a B n : ℕ) (read_ : view m a B=Code.field B n) (len : n<2^B):
    ExplicitAddress.numeric m a B=n:=by
  have h:=congrArg ResidueGrammar.value read_
  rw [value_view] at h
  exact h.trans ((ResidueEvidence.number_of (FiniteThreshold.digits B n)).trans (FiniteThreshold.number_digits B n len))

theorem declared (C : Circuit (Fin w)) (aux : List Bool) :
    let s:=shape C
    let l:=layout s
    let m:=tape (word C) aux
    ExplicitAddress.numeric m l.inputs s.B=w ∧ ExplicitAddress.numeric m l.gates s.B=C.gates ∧
    ExplicitAddress.numeric m l.out s.B=Code.address C.output:=by
  obtain ⟨_,_,_,A,G,_,O,_⟩:=fields C aux
  have enough:=Code.room w C.gates
  have out_:=Code.address_lt C.output
  exact ⟨numeric_field _ _ _ w A (by change w<2^(Code.width w C.gates);omega),
    numeric_field _ _ _ C.gates G (by change C.gates<2^(Code.width w C.gates);omega),
    numeric_field _ _ _ _ O (by change _<2^(Code.width w C.gates);omega)⟩

theorem source_table (C : Circuit (Fin w)) (aux : List Bool) :
    let s:=shape C
    let l:=layout s
    let m:=tape (word C) aux
    decode w (source m C.gates s.B l.table) C.gates=some C.table:=by
  let s:=shape C
  let l:=layout s
  let m:=tape (word C) aux
  obtain ⟨_,_,_,_,_,block,_,_⟩:=fields C aux
  have parsed:=read_table m w C.gates s.B l.table C.gates le_rfl []
  simp only [Nat.sub_self,Nat.zero_mul,Nat.add_zero,List.append_nil] at parsed
  have hit:=Code.block_roundtrip s.B C.table (by have:=Code.room w C.gates;change w+C.gates≤2^(Code.width w C.gates);omega) []
  rw [List.append_nil] at hit
  rw [show view m l.table (C.gates*(6+2*s.B))=Code.block s.B C.table from block,hit] at parsed
  cases eq:decode w (source m C.gates s.B l.table) C.gates with
  | none=>rw [eq] at parsed;contradiction
  | some p=>
    rw [eq] at parsed
    have equal : C.table=p:=(Prod.mk.inj (Option.some.inj parsed)).1
    exact equal ▸ eq

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.source_table
