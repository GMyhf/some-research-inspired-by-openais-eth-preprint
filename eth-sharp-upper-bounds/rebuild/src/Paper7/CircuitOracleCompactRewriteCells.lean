import Paper7.CircuitOracleCompactRewriteTable

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Gates Preparation

def cellBytes (B b : ℕ) (D : List (Fin w)) (mark : Mark) (v : Bool) (tail : List Entry):Word:=match mark with
  | .literal=>[v]
  | .rest=>[]
  | .dummy=>CircuitEncoding.Code.field b 0
  | .live=>CircuitEncoding.Code.field b (CompactFile.rename D (Bounded.value (v::(tail.take (B-1)).map Prod.snd) 0))
def denseBytes (B b : ℕ) (D : List (Fin w)):List Entry→Word
  | []=>[]
  | (tag,v)::xs=>cellBytes B b D tag v xs++denseBytes B b D xs

theorem literal_bytes (B b : ℕ) (D : List (Fin w)) (bits : Word) (tail : List Entry):
    denseBytes B b D (plainCells .literal bits++tail)=bits++denseBytes B b D tail:=by
  induction bits with
  | nil=>rfl
  | cons v vs ih=>simp only [plainCells,List.map_cons,List.cons_append,denseBytes,cellBytes] at *;rw [ih];rfl
theorem omitted (B b : ℕ) (D : List (Fin w)) (bits : Word) (tail : List Entry):
    denseBytes B b D (plainCells .rest bits++tail)=denseBytes B b D tail:=by
  induction bits with
  | nil=>rfl
  | cons v vs ih=>simp only [plainCells,List.map_cons,List.cons_append,denseBytes,cellBytes,List.nil_append] at *;exact ih

theorem field_bytes (B b : ℕ) (D : List (Fin w)) (tag : Mark) (possible:tag=.live ∨ tag=.dummy)
    (bits : Word) (tail : List Entry) (pos:0<B) (len:bits.length=B):
    denseBytes B b D (fieldCells tag bits++tail)=
      (if tag=.live then CircuitEncoding.Code.field b (CompactFile.rename D (Bounded.value bits 0)) else CircuitEncoding.Code.field b 0)++denseBytes B b D tail:=by
  cases bits with
  | nil=>simp only [List.length_nil] at len;omega
  | cons v vs=>
    have eq:B-1=(plainCells .rest vs).length:=by simp only [plainCells,List.length_map,List.length_cons] at len ⊢;omega
    rcases possible with rfl|rfl
    · simp only [fieldCells,List.cons_append,denseBytes,cellBytes,if_true,eq,List.take_left,cells_plain,omitted]
    · simp only [fieldCells,List.cons_append,denseBytes,cellBytes,if_neg (show Mark.dummy≠.live by decide),omitted]

theorem token_output (B b : ℕ) (D : List (Fin w)) (ts : List CompactFile.Token) (tail : List Entry) (pos:0<B)
    (valid:∀a∈ts,Well B a):denseBytes B b D (ts.flatMap tokenCells++tail)=ts.flatMap (CompactFile.rewrite b D)++denseBytes B b D tail:=by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    have tail_:=ih (fun a h=>valid a (List.mem_cons_of_mem _ h))
    have good:=valid a (List.mem_cons_self ..)
    cases a with
    | literal bs=>simp only [List.flatMap_cons,List.append_assoc,tokenCells,literal_bytes,CompactFile.rewrite,tail_]
    | pointer bs=>simp only [List.flatMap_cons,List.append_assoc,tokenCells,field_bytes B b D .live (Or.inl rfl) bs _ pos good,if_true,CompactFile.rewrite,tail_]
    | unused bs=>simp only [List.flatMap_cons,List.append_assoc,tokenCells,field_bytes B b D .dummy (Or.inr rfl) bs _ pos good,
        if_neg (show Mark.dummy≠.live by decide),CompactFile.rewrite,tail_]

theorem file (C : Circuit w):let B:=CircuitEncoding.Code.width w C.gates;let D:=CompactWords.names C
    let b:=CircuitEncoding.Code.width D.length C.gates
    header b D.length C.gates++denseBytes B b D ((entries C).drop (3*B+1))=File.write (CompactWords.dense C):=by
  let B:=CircuitEncoding.Code.width w C.gates
  let D:=CompactWords.names C
  let b:=CircuitEncoding.Code.width D.length C.gates
  let ls:=(CompactFile.groups B C.table).flatten
  let z:=CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)
  have headerSize:(plainCells .literal (header B w C.gates)).length=3*B+1:=by simp [plainCells,header,Fields.unary,CircuitEncoding.Code.field_length];omega
  have drop_:(entries C).drop (3*B+1)=ls.flatMap tokenCells++fieldCells .live z:=by
    change List.drop (3*B+1) (plainCells .literal (header B w C.gates)++(ls.flatMap tokenCells++fieldCells .live z))=_
    rw [←headerSize,List.drop_left]
  have tail_:=field_bytes B b D .live (Or.inl rfl) z [] (Nat.succ_pos _) (CircuitEncoding.Code.field_length ..)
  simp only [List.append_nil,if_true,denseBytes] at tail_
  change header b D.length C.gates++denseBytes B b D ((entries C).drop (3*B+1))=_
  rw [drop_,token_output B b D ls (fieldCells .live z) (Nat.succ_pos _) (proper B C.table),tail_]
  have src:=CompactFile.complete C
  change header b D.length C.gates++((ls++[CompactFile.ptr B C.output]).flatMap (CompactFile.rewrite b D))=_ at src
  simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,CompactFile.ptr,CompactFile.rewrite,z] using src

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.file



