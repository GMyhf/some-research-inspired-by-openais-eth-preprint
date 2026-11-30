import Paper7.CircuitOracleCompactMarkCells

/-! A live mark selects exactly the original width-B slice beginning
there. This includes a selected primary output, repeated oracle
arguments, and address zero whenever it is really read. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Gates SharedCircuit

def gather (B : ℕ):List Entry→List Word
  | []=>[]
  | (m,b)::tail=>if m=.live then (b::((tail.take (B-1)).map Prod.snd))::gather B tail else gather B tail

theorem skip (B : ℕ) (m : Mark) (xs : Word) (tail : List Entry) (off:m≠.live):
    gather B (plainCells m xs++tail)=gather B tail:=by induction xs with
  | nil=>rfl
  | cons b xs ih=>simpa only [plainCells,List.map_cons,List.cons_append,gather,if_neg off] using ih

theorem named (B : ℕ) (m : Mark) (xs : Word) (tail : List Entry) (pw:0<B) (len:xs.length=B):
    gather B (fieldCells m xs++tail)=(if m=.live then [xs] else [])++gather B tail:=by
  cases xs with
  | nil=>simp only [List.length_nil] at len;omega
  | cons b bs=>
    have n:B-1=bs.length:=by simp only [List.length_cons] at len;omega
    have size:(plainCells .rest bs).length=bs.length:=List.length_map ..
    simp only [fieldCells,List.cons_append,gather,n,←size,List.take_left,cells_plain,skip B .rest bs tail (by decide)]
    by_cases h:m=.live <;>simp [h]

def Well (B : ℕ):CompactFile.Token→Prop | .literal _=>True | .pointer v | .unused v=>v.length=B
theorem proper_arg (B : ℕ) (v : Arg w n):∀a∈CompactFile.arg B v,Well B a:=by
  cases v <;>simp [CompactFile.arg,CompactFile.ptr,Well,CircuitEncoding.Code.field_length]
theorem proper_gate (B : ℕ) (g : Op w n):∀a∈CompactFile.gate B g,Well B a:=by
  cases g with
  | ordinary g=>cases g <;>simp [CompactFile.gate,CompactFile.ordinary,CompactFile.ptr,CompactFile.zero,Well,CircuitEncoding.Code.field_length]
  | ask ps=>
    intro t h;simp only [CompactFile.gate,List.mem_cons,List.mem_flatMap] at h
    rcases h with rfl|⟨v,_,h⟩
    · trivial
    · exact proper_arg B v t h
theorem proper (B : ℕ) (p : Program (Op w) n):∀a∈(CompactFile.groups B p).flatten,Well B a:=by
  induction p with
  | empty=>simp [CompactFile.groups]
  | push p g ih=>
    intro t h;simp only [CompactFile.groups,List.flatten_cons,List.mem_append] at h
    exact h.elim (proper_gate B g t) (ih t)

theorem tokens (B : ℕ) (ts : List CompactFile.Token) (tail : List Entry) (pw:0<B)
    (safe:∀a∈ts,Well B a):
    gather B (ts.flatMap tokenCells++tail)=ts.filterMap CompactFile.Token.field++gather B tail:=by
  induction ts with
  | nil=>rfl
  | cons t ts ih=>
    have rest:=ih (fun v h=>safe v (List.mem_cons_of_mem _ h))
    have type_:=safe t (List.mem_cons_self ..)
    cases t with
    | literal v=>simpa only [List.flatMap_cons,List.append_assoc,tokenCells,skip B .literal v _ (by decide),List.filterMap_cons_none,
        CompactFile.Token.field] using rest
    | pointer v=>
      simp only [List.flatMap_cons,List.append_assoc,tokenCells,named B .live v _ pw type_,if_true,List.nil_append,rest,List.filterMap_cons,
        CompactFile.Token.field,List.cons_append]
    | unused v=>
      simp only [List.flatMap_cons,List.append_assoc,tokenCells,named B .dummy v _ pw type_,if_neg (show Mark.dummy≠.live by decide),List.nil_append,rest,
        List.filterMap_cons,CompactFile.Token.field]
theorem all_pointers (C : Circuit w):let B:=CircuitEncoding.Code.width w C.gates
    gather B (entries C)=(CompactFile.groups B C.table).flatten.filterMap CompactFile.Token.field++
      [CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)]:=by
  let B:=CircuitEncoding.Code.width w C.gates
  let z:=CircuitEncoding.Code.field B (CircuitEncoding.Code.address C.output)
  have p:0<B:=Nat.succ_pos _
  have last:=named B .live z [] p (CircuitEncoding.Code.field_length ..)
  simp only [List.append_nil,if_true,gather] at last
  simp only [entries,skip B .literal _ _ (by decide),tokens B _ _ p (proper B C.table),last,z,B]
end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.all_pointers

