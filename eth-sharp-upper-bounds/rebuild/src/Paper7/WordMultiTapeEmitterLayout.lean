import Paper7.WordMultiTapeEmitterLoop

/-! Static coordinate reordering, finite template blocks, and delimited
unary fields compile through the same actual counter instructions. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

def pull (e : Fin h→Fin k) (A : Printer Z h) : Printer Z k where
  scratch:=A.scratch;fee:=A.fee;text:=fun v=>A.text (v ∘ e)
  stmt:=fun p w=>A.stmt (p ∘ e) w
  run:=by
    intro K p w s N outer clean limit
    exact A.run (p ∘ e) w s N (fun i=>outer (e i)) clean (fun i=>limit (e i))

def block (xs : List α) (A : α→Printer Z k) : Printer Z k:=xs.foldr (fun x tail=>append (A x) tail) empty
theorem block_value (xs : List α) (A : α→Printer Z k) (v : Fin k→ℕ) :
    (block xs A).text v=xs.flatMap (fun x=>(A x).text v):=by
  induction xs with
  | nil=>rfl
  | cons x tail ih=>change (A x).text v++(block tail A).text v=_;rw [ih];rfl

def field (i : Fin k) (digit stop : Z) : Printer Z k:=append (copies i digit) (letter stop)
theorem field_value (i : Fin k) (digit stop : Z) (v : Fin k→ℕ) :
    (field i digit stop).text v=List.replicate (v i) digit++[stop]:=rfl

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.block_value
