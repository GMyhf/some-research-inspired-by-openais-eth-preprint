import Paper7.DNNFExplicitPrintedDecoder
import Paper7.DNNFExplicitCircuitRecords

namespace Paper7.DNNF.Explicit.CircuitFile
open CounterBank
open Printed (readNat read_unary)

def readRecord (xs : List Token) : Option (Record×List Token) := do
  let (tag,xs)←readNat xs
  let (a,xs)←readNat xs
  let (b,xs)←readNat xs
  pure (⟨tag,a,b⟩,xs)

theorem read_record (r : Record) (rest : List Token) :
    readRecord (record r++rest)=some (r,rest) := by
  unfold readRecord record
  simp [List.append_assoc,read_unary]

def readRows : ℕ→List Token→Option (List Record)
  | _,[]=>some []
  | 0,_::_=>none
  | n+1,x::xs=>do
    let (r,rest)←readRecord (x::xs)
    let rs←readRows n rest
    pure (r::rs)

theorem record_nonempty (r : Record) : record r≠[] := by simp [record,unary]

theorem read_rows (rs : List Record) (fuel : ℕ) (enough : rs.length≤fuel) :
    readRows fuel (rs.flatMap record)=some rs := by
  induction rs generalizing fuel with
  | nil=>cases fuel <;> rfl
  | cons r rs ih=>
    cases fuel with
    | zero=>simp at enough
    | succ fuel=>
      have tail:rs.length≤fuel:=by simpa using enough
      obtain ⟨x,xs,eq⟩:=List.exists_cons_of_ne_nil (record_nonempty r)
      have first:=read_record r (rs.flatMap record)
      simp only [List.flatMap_cons,eq,List.cons_append,readRows]
      simp only [eq,List.cons_append] at first
      rw [first]
      change (readRows fuel (rs.flatMap record)).bind (fun rest=>some (r::rest))=some (r::rs)
      rw [ih fuel tail]
      rfl

theorem exact_file (es : List Printed.Edge) : readRows (7*es.length+1) (file es)=some (rows es) := by
  exact read_rows _ _ (by rw [rows_length])

#print axioms exact_file
end Paper7.DNNF.Explicit.CircuitFile
