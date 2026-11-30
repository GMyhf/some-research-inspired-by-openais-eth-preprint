import Paper7.CircuitOracleCompactMarkFields

namespace Paper7.CircuitLanguages.Relativized.Counter.MarkScan
open Preparation Gates Control

def TokenMarks : CompactFile.Token→Word
  | .literal xs=>marked .literal xs
  | .pointer xs=>fieldMarks .live .rest xs
  | .unused xs=>fieldMarks .dummy .rest xs
def marks (ts : List CompactFile.Token):=ts.flatMap TokenMarks
def kind (on : Bool):Mark:=if on then .live else .dummy
def operands (a b : Bool):=(field (kind a) .rest).thenDo (field (kind b) .rest)
def front (n : ℕ) (a b : Bool):=(literal n).thenDo (operands a b)
def frontFee (n B : ℕ):=6*n+1+1+(14*B+9+1+(14*B+9))

theorem front_run (s : Bank) (h x y : Word) (b c : Bool) (lx:x.length=s.width) (ly:y.length=s.width)
    (pos:0<s.width) (empty:s.field=0):
    Reads (front h.length b c) (h++(x++y)) s (s.consume (h.length+(x.length+y.length)))
      (marked .literal h++(fieldMarks (kind b) .rest x++fieldMarks (kind c) .rest y)) (frontFee h.length s.width):=by
  have l:=literals h s
  let u:=s.consume h.length
  have a:=field_run (kind b) .rest x u lx pos empty
  have d:=field_run (kind c) .rest y (u.consume x.length) ly pos empty
  have p:=join l (join a d)
  simpa only [front,operands,frontFee,u,consume_add,Nat.add_assoc] using p

def ordinary:Piece 13:=(literal 1).thenDo (choose looking (front 6 true true)
  ((literal 1).thenDo (choose looking (front 5 true false) (front 5 false false))))
def ordinaryFee (B : ℕ):=28*B+75

theorem binary (s : Bank) (a b c d : Bool) (x y : Word) (lx:x.length=s.width) (ly:y.length=s.width) (pos:0<s.width) (empty:s.field=0):
    let h:Word:=[false,true,false,a,b,c,d]
    Reads ordinary (h++(x++y)) s (s.consume (h.length+(x.length+y.length)))
      (marked .literal h++(fieldMarks .live .rest x++fieldMarks .live .rest y)) (ordinaryFee s.width):=by
  let h:Word:=[true,false,a,b,c,d]
  have header:=literals [false] s
  have body:=front_run (s.consume 1) h x y true true lx ly pos empty
  change Reads (front 6 true true) (true::(false::a::b::c::d::(x++y))) _ _ _ _ at body
  have passage:=select (P:=front 6 true true) (Q:=(literal 1).thenDo (choose looking (front 5 true false) (front 5 false false))) (b:=true) body
  have both:=join header passage
  rw [consume_add] at both
  apply more (T:=7+1+(1+frontFee 6 s.width)) _ (by unfold ordinaryFee frontFee;omega)
  simpa only [ordinary,h,marked,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,kind,
    if_true,List.length_cons,List.length_nil,List.singleton_append,show 1+(6+(x.length+y.length))=7+(x.length+y.length) by omega] using both

theorem small (s : Bank) (u a b c d : Bool) (x y : Word) (lx:x.length=s.width) (ly:y.length=s.width) (pos:0<s.width) (empty:s.field=0):
    let h:Word:=[false,false,u,a,b,c,d]
    Reads ordinary (h++(x++y)) s (s.consume (h.length+(x.length+y.length)))
      (marked .literal h++(fieldMarks (kind u) .rest x++fieldMarks .dummy .rest y)) (ordinaryFee s.width):=by
  let h:Word:=[u,a,b,c,d]
  have tag:=literals [false] s
  have type_:=literals [false] (s.consume 1)
  have body:=front_run ((s.consume 1).consume 1) h x y u false lx ly pos empty
  rw [show front h.length u false=(if u then front 5 true false else front 5 false false) by cases u <;>rfl] at body
  have inner:=join type_ (select (b:=u) (P:=front 5 true false) (Q:=front 5 false false) body)
  have outer:=select (P:=front 6 true true) (Q:=(literal 1).thenDo (choose looking (front 5 true false) (front 5 false false))) (b:=false) inner
  have both:=join tag outer
  rw [consume_add,consume_add] at both
  apply more (T:=7+1+(1+(7+1+(1+frontFee 5 s.width)))) _ (by unfold ordinaryFee frontFee;omega)
  simpa only [ordinary,h,marked,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc,kind,
    Bool.false_eq_true,if_false,List.length_cons,List.length_nil,List.singleton_append,
    show 1+(1+(5+(x.length+y.length)))=7+(x.length+y.length) by omega] using both

end Paper7.CircuitLanguages.Relativized.Counter.MarkScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.binary
#print axioms Paper7.CircuitLanguages.Relativized.Counter.MarkScan.small

