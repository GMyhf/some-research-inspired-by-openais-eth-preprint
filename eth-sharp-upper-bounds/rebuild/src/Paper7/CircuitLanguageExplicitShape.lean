import Paper7.CircuitLanguageExplicitSource

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open CircuitEncoding NativeBinary ResidueSegments

theorem canonical_answer (C : Circuit (Fin w)) (aux : List Bool):
    let s:=shape C
    let m:=tape (word C) aux
    answer s m=C.eval (ResidueSlices.rawBits m (layout s).assignment w):=by
  apply Bool.eq_iff_iff.mpr
  apply (answer_iff (shape C) (tape (word C) aux)).trans
  have tab:=source_table C aux
  have out_:=(declared C aux).2.2
  dsimp only at tab out_ ⊢
  have outwire : Code.wire w C.gates (ExplicitAddress.numeric (tape (word C) aux) (layout (shape C)).out (shape C).B)=some C.output:=by
    rw [out_,Code.wire_address]
  constructor
  · rintro ⟨t,o,ht,ho,val_⟩
    have et : C.table=t:=Option.some.inj (tab.symm.trans ht)
    have eo : C.output=o:=Option.some.inj (outwire.symm.trans ho)
    cases et;cases eo;exact val_
  · intro val_;exact ⟨C.table,C.output,tab,outwire,val_⟩

theorem only_shape (C : Circuit (Fin w)) (aux : List Bool) (s : Shape ℕ) (N : ℕ)
    (h : accepted s N (tape (word C) aux)):s=shape C:=by
  let raw:=tape (word C) aux
  let q:=shape C
  let l:=layout s
  let L:=layout q
  obtain ⟨⟨out_,pins_,tag_,_⟩,_,gates_,_⟩:=h
  obtain ⟨outer,initial,tag,_,_,_,_,_⟩:=fields C aux
  have sizes : l.size=L.size:=unique_header raw 0 _ _ out_ outer
  have root:l.pins=L.pins:=congrArg (·+1) sizes
  have width:s.w=w:=unique_header raw L.pins _ _ (root ▸ pins_) initial
  have tagAt:l.tag=L.tag:=by change l.pins+(s.w+1)=L.pins+(w+1);rw [root,width]
  have fileWidth:s.B=q.B:=unique_header raw L.tag _ _ (tagAt ▸ tag_) tag
  have loc:l.gates=L.gates:=by change l.tag+(s.B+1)+s.B=L.tag+(q.B+1)+q.B;rw [tagAt,fileWidth]
  have original:= (declared C aux).2.1
  change ExplicitAddress.numeric raw l.gates s.B=s.g at gates_
  rw [loc,fileWidth] at gates_
  have count:s.g=C.gates:=gates_.symm.trans original
  cases s
  simp only [shape,Shape.mk.injEq]
  exact ⟨width,count,fileWidth⟩

theorem packet_length (C : Circuit (Fin w)) (aux : List Bool):
    (bytes (word C) aux).length=(layout (shape C)).assignment+aux.length:=by
  rw [bytes,List.length_append,unary_length,List.length_append,word_length,(dimensions (shape C)).1];omega

theorem canonical (C : Circuit (Fin w)) (aux : List Bool) :
    let q:=shape C
    let l:=layout q
    let raw:=tape (word C) aux
    let N:=(bytes (word C) aux).length
    accepted q N raw ↔ (∀ i < aux.length-w,raw (l.assignment+w+i:ℕ)=false) ∧
      C.eval (ResidueSlices.rawBits raw l.assignment w)=true:=by
  let s:=shape C
  let l:=layout s
  let raw:=tape (word C) aux
  let N:=(bytes (word C) aux).length
  have length_ : N-(l.assignment+w)=aux.length-w:=by rw [show N=l.assignment+aux.length from packet_length C aux];omega
  obtain ⟨outer,pins,tag,_,_,_,_,_⟩:=fields C aux
  obtain ⟨nw,ng,_⟩:=declared C aux
  have value:=canonical_answer C aux
  change (Flags s N raw ∧ ExplicitAddress.numeric raw l.inputs s.B=w ∧ ExplicitAddress.numeric raw l.gates s.B=C.gates ∧ answer s raw=true)↔_
  rw [show answer s raw=C.eval (ResidueSlices.rawBits raw l.assignment w) from value]
  constructor
  · rintro ⟨⟨_,_,_,tail⟩,_,_,acc⟩
    change ∀i<N-(l.assignment+w),raw (l.assignment+w+i:ℕ)=false at tail
    exact ⟨length_ ▸ tail,acc⟩
  · rintro ⟨tail,acc⟩;exact ⟨⟨outer,pins,tag,fun i hi=>tail i (length_ ▸ hi)⟩,nw,ng,acc⟩

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.only_shape
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.canonical



