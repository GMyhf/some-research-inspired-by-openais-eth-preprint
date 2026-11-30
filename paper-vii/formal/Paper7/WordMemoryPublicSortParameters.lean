import Paper7.WordMemoryPublicSortWriter

/-! The original dyadic loop carries fixed public layout coordinates
through every nested block. Widths, banks and scratch addresses remain
actual counter arguments to both exchange and reversal writers. -/
namespace Paper7.WordSimulation.Bitonic.PublicTrace.Parameters
open MultiTape.CounterCode.Stmt.Emitter MultiTape.CounterCode.Stmt.Emitter.Public

abbrev Args (m k : ℕ):=Fin m → Term k
def up (q : Args m k):Args m (k+1):=fun i=>(q i).up
def params (q : Args m k) (v : Fin k → ℕ):Fin m → ℕ:=fun i=>(q i).eval v
theorem retained (q : Args m k) (v : Fin k → ℕ) (j : ℕ):params (up q) (extend v j)=params q v:=
  funext (fun i=>Term.lifted (q i) v j)

structure Writer (m : ℕ) (Z : Type) where
  exchange {k : ℕ} : Args m k → Term k → Term k → Printer Z k
  reverse {k : ℕ} : Args m k → Term k → Term k → Printer Z k
structure Meaning (H : Writer m Z) (encode : (Fin m → ℕ) → Event → List Z):Prop where
  exchange : ∀{k : ℕ}(q:Args m k)(a b:Term k)(v:Fin k → ℕ),
    (H.exchange q a b).text v=encode (params q v) (.exchange (a.eval v) (b.eval v))
  reverse : ∀{k : ℕ}(q:Args m k)(a b:Term k)(v:Fin k → ℕ),
    (H.reverse q a b).text v=encode (params q v) (.reverse (a.eval v) (b.eval v))

def crossWriter (H : Writer m Z) (q : Args m k) (base half : Term k):Printer Z k:=
  forBound half (H.exchange (up q) (base.up.plus index) ((base.up.plus half.up).plus index))
theorem cross_written {H : Writer m Z} {encode} (good:Meaning H encode) (q : Args m k) (a h : Term k) (v : Fin k → ℕ):
    (crossWriter H q a h).text v=(cross (a.eval v) (h.eval v)).flatMap (encode (params q v)):=by
  rw [crossWriter,repeated];simp only [cross,List.flatMap_map]
  apply List.flatMap_congr;intro j _;rw [good.exchange,retained]
  simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_value]

def mergeAt (H : Writer m Z) (q : Args m k) (base size i : Term k):Printer Z k:=
  dyadicLoop true size ((divides (twice index) i.up).select (crossWriter H (up q) (base.up.plus i.up) index) empty)
theorem merge_at_written {H : Writer m Z} {encode} (good:Meaning H encode)
    (q : Args m k) (a size i : Term k) (v : Fin k → ℕ) (eq:size.eval v=slots l):
    (mergeAt H q a size i).text v=(mergeRow l (a.eval v) (i.eval v)).flatMap (encode (params q v)):=by
  classical
  rw [mergeAt,dyadic_layers _ _ _ _ eq];simp only [if_true,mergeRow,List.flatMap_assoc]
  apply List.flatMap_congr;intro d _;rw [Test.selected]
  simp only [divided,twice,Term.plus,Term.eval,Bin.eval,index_value,Term.lifted,cross_written good,slots,empty,retained]
  split <;>rfl

def mergeWriter (H : Writer m Z) (q : Args m k) (base size : Term k):Printer Z k:=
  forBound size (mergeAt H (up q) base.up size.up index)
theorem merge_written {H : Writer m Z} {encode} (good:Meaning H encode)
    (q : Args m k) (a size : Term k) (v : Fin k → ℕ) (eq:size.eval v=slots l):
    (mergeWriter H q a size).text v=(mergeGrid l (a.eval v)).flatMap (encode (params q v)):=by
  rw [mergeWriter,repeated,eq,mergeGrid,tab,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  rw [merge_at_written good _ _ _ _ _ ((Term.lifted size v j).trans eq),Term.lifted,index_value,retained]

def stageWriter (H : Writer m Z) (q : Args m k) (base half : Term k):Printer Z k:=
  append (H.reverse q (base.plus half) half) (mergeWriter H q base (twice half))
theorem stage_written {H : Writer m Z} {encode} (good:Meaning H encode)
    (q : Args m k) (a h : Term k) (v : Fin k → ℕ) (eq:h.eval v=slots l):
    (stageWriter H q a h).text v=(stage l (a.eval v)).flatMap (encode (params q v)):=by
  have sz:(twice h).eval v=slots (l+1):=by change h.eval v+h.eval v=_;rw [eq];rfl
  change (H.reverse q (a.plus h) h).text v++_=_
  rw [good.reverse,merge_written good _ _ _ _ sz];simp only [stage,List.flatMap_cons,Term.plus,Term.eval,Bin.eval,eq]

def sortEnd (H : Writer m Z) (q : Args m k) (base size i : Term k):Printer Z k:=
  let end_:=i.up.plus (.constant 1)
  dyadicLoop false size ((divides (twice index) end_).select
    (stageWriter H (up q) (base.up.plus (end_.minus (twice index))) index) empty)
theorem sort_end_written {H : Writer m Z} {encode} (good:Meaning H encode)
    (q : Args m k) (a size i : Term k) (v : Fin k → ℕ) (eq:size.eval v=slots l):
    (sortEnd H q a size i).text v=(sortRow l (a.eval v) (i.eval v)).flatMap (encode (params q v)):=by
  classical
  rw [sortEnd,dyadic_layers _ _ _ _ eq];simp only [Bool.false_eq_true,if_false,sortRow,List.flatMap_assoc]
  apply List.flatMap_congr;intro d _;rw [Test.selected]
  simp only [divided,twice,Term.plus,Term.minus,Term.eval,Bin.eval,index_value,Term.lifted,
    stage_written good _ _ _ _ (index_value v (slots d)),slots,empty,retained]
  split <;>rfl

def sortWriter (H : Writer m Z) (q : Args m k) (base size : Term k):Printer Z k:=
  forBound size (sortEnd H (up q) base.up size.up index)
theorem sort_written {H : Writer m Z} {encode} (good:Meaning H encode)
    (q : Args m k) (a size : Term k) (v : Fin k → ℕ) (eq:size.eval v=slots l):
    (sortWriter H q a size).text v=(trace (sort l) (a.eval v)).flatMap (encode (params q v)):=by
  rw [←sort_generated,sortWriter,repeated,eq,sortGrid,tab,List.flatMap_assoc];apply List.flatMap_congr;intro j _
  rw [sort_end_written good _ _ _ _ _ ((Term.lifted size v j).trans eq),Term.lifted,index_value,retained]

end Paper7.WordSimulation.Bitonic.PublicTrace.Parameters
#print axioms Paper7.WordSimulation.Bitonic.PublicTrace.Parameters.sort_written
