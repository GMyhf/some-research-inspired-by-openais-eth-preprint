import Paper7.WordMemoryPublicDyadicLoops

/-! A single finite public program emits the canonical compare/exchange
and reversal templates in their original order. All loop tests, address
sums and dyadic-width scans are actual charged counter instructions. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

structure Writer (Z : Type) where
  exchange {k : ℕ} : Term k→Term k→Printer Z k
  reverse {k : ℕ} : Term k→Term k→Printer Z k
structure Meaning (H : Writer Z) (encode : Event→List Z):Prop where
  exchange : ∀{k : ℕ}(a b : Term k)(v : Fin k→ℕ),(H.exchange a b).text v=encode (.exchange (a.eval v) (b.eval v))
  reverse : ∀{k : ℕ}(a b : Term k)(v : Fin k→ℕ),(H.reverse a b).text v=encode (.reverse (a.eval v) (b.eval v))

def twice (h : Term k):=h.plus h
def crossWriter (H : Writer Z) (base half : Term k):Printer Z k:=
  forBound half (H.exchange (base.up.plus index) ((base.up.plus half.up).plus index))

theorem cross_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode) (a h : Term k) (v : Fin k→ℕ):
    (crossWriter H a h).text v=(cross (a.eval v) (h.eval v)).flatMap encode:=by
  rw [crossWriter,repeated];simp only [cross,List.flatMap_map]
  apply List.flatMap_congr;intro j _;rw [good.exchange]
  simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]

def mergeAt (H : Writer Z) (base size i : Term k):Printer Z k:=
  dyadicLoop true size ((divides (twice index) i.up).select (crossWriter H (base.up.plus i.up) index) empty)

theorem merge_at_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode)
    (a size i : Term k) (v : Fin k→ℕ) (eq:size.eval v=slots l):
    (mergeAt H a size i).text v=(mergeRow l (a.eval v) (i.eval v)).flatMap encode:=by
  classical
  rw [mergeAt,dyadic_layers _ _ _ _ eq];simp only [if_true,mergeRow,List.flatMap_assoc]
  apply List.flatMap_congr;intro d _;rw [Test.selected]
  simp only [divided,twice,Term.plus,Term.eval,Bin.eval,index_value,Term.lifted,cross_written good,slots,empty]
  split <;> rfl

def mergeWriter (H : Writer Z) (base size : Term k):Printer Z k:=
  forBound size (mergeAt H base.up size.up index)

theorem merge_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode)
    (a size : Term k) (v : Fin k→ℕ) (eq:size.eval v=slots l):
    (mergeWriter H a size).text v=(mergeGrid l (a.eval v)).flatMap encode:=by
  rw [mergeWriter,repeated,eq,mergeGrid,tab,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  rw [merge_at_written good _ _ _ _ ((Term.lifted size v j).trans eq),Term.lifted,index_value]

def stageWriter (H : Writer Z) (base half : Term k):Printer Z k:=
  append (H.reverse (base.plus half) half) (mergeWriter H base (twice half))

theorem stage_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode)
    (a h : Term k) (v : Fin k→ℕ) (eq:h.eval v=slots l):
    (stageWriter H a h).text v=(stage l (a.eval v)).flatMap encode:=by
  have sz:(twice h).eval v=slots (l+1):=by change h.eval v+h.eval v=_;rw [eq];rfl
  change (H.reverse (a.plus h) h).text v++_=_
  rw [good.reverse,merge_written good _ _ _ sz];simp only [stage,List.flatMap_cons,Term.plus,Term.eval,Bin.eval,eq]

def sortEnd (H : Writer Z) (base size i : Term k):Printer Z k:=
  let end_:=(i.up.plus (.constant 1))
  dyadicLoop false size ((divides (twice index) end_).select (stageWriter H (base.up.plus (end_.minus (twice index))) index) empty)

theorem sort_end_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode)
    (a size i : Term k) (v : Fin k→ℕ) (eq:size.eval v=slots l):
    (sortEnd H a size i).text v=(sortRow l (a.eval v) (i.eval v)).flatMap encode:=by
  classical
  rw [sortEnd,dyadic_layers _ _ _ _ eq];simp only [Bool.false_eq_true,if_false,sortRow,List.flatMap_assoc]
  apply List.flatMap_congr;intro d _;rw [Test.selected]
  simp only [divided,twice,Term.plus,Term.minus,Term.eval,Bin.eval,index_value,Term.lifted,
    stage_written good _ _ _ (index_value v (slots d)),slots,empty]
  split <;> rfl

def sortWriter (H : Writer Z) (base size : Term k):Printer Z k:=
  forBound size (sortEnd H base.up size.up index)

theorem sort_written {H : Writer Z} {encode : Event→List Z} (good:Meaning H encode)
    (a size : Term k) (v : Fin k→ℕ) (eq:size.eval v=slots l):
    (sortWriter H a size).text v=(trace (sort l) (a.eval v)).flatMap encode:=by
  rw [←sort_generated,sortWriter,repeated,eq,sortGrid,tab,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  rw [sort_end_written good _ _ _ _ ((Term.lifted size v j).trans eq),Term.lifted,index_value]

end Paper7.WordSimulation.Bitonic.PublicTrace
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.sort_written
