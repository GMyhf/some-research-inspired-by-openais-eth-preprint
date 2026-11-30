import Paper7.QuadraticVerifierPhysicalOutputRows
import Paper7.CircuitLanguageFamilyFilePublic

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Layout
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation CircuitLanguages.Preparation.CountCompiler
open CompactOutput QuerySegments

def routed (N S r j : Term k):Slot k:=ExactWidth.Named.chosen N (terminal N.up S.up (last k))
  (row N.up S.up (last k) r.up j.up)
theorem local_row (N S r j : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    let n:=N.eval v;let s:=S.eval v;let p:=actualStage m n s
    (routed N S r j).see v m=(group m n s p (n-p) (r.eval v))[j.eval v]?:=by
  let n:=N.eval v;let s:=S.eval v;let p:=actualStage m n s
  have cap:p≤n:=by simpa only [Nat.zero_add] using (end_spec (running m n s) n 0).2.1
  rw [routed,ExactWidth.Named.unique_choice _ _ _ v m p cap (by
    intro t h;simpa only [Term.lifted,last_at] using terminal_value N.up S.up (last k) (CounterCode.Stmt.Emitter.extend v t) m
      (by simpa only [Term.lifted,last_at] using h))]
  simpa only [Term.lifted,last_at] using row_bytes N.up S.up (last k) r.up j.up (CounterCode.Stmt.Emitter.extend v p) m

def scan (N S : Term k):=routed N.up.up S.up.up (last k).up (last (k+1))
def blueprint (N S : Term k):Formula (k+3):=.branch (column k) (.constant 0)
  (FormulaFootprint.lifted (scan N S).mask) (FormulaFootprint.lifted (scan N S).data)
def H (N : Term k):=(widthT N).plus (.constant 2)
def R (S : Term k):=S.plus (.constant 3)
def printer (N S : Term k):Family k:=.seq (complete N S) (PairGrid.paint (R S) (H N) (blueprint N S))
def select (N S : Term k):=PairGrid.selection (R S) (H N) (blueprint N S)

theorem bit_slot (N S : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r j : ℕ):
    let n:=N.eval v;let s:=S.eval v;let p:=actualStage m n s
    (if (blueprint N S).value (env v r j 0) m then some ((blueprint N S).value (env v r j 1) m) else none)=(group m n s p (n-p) r)[j]?:=by
  let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [blueprint,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (scan N S).mask).value (CounterCode.Stmt.Emitter.extend V 0) m then some ((FormulaFootprint.lifted (scan N S).data).value (CounterCode.Stmt.Emitter.extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  change (scan N S).see V m=_
  simpa only [V,Term.lifted,last_at] using local_row N.up.up S.up.up (last k).up (last (k+1)) V m

theorem result_file (N S : Term k) (v : Fin k→ℕ) (old : ℤ→Bool):
    let m:=rows 0 old ((complete N S).rows v)
    FamilyFile.result (printer N S) (select N S) v old=format (readFile m (N.eval v) (S.eval v) (N.eval v) 0):=by
  let m:=rows 0 old ((complete N S).rows v);let n:=N.eval v;let s:=S.eval v;let p:=actualStage m n s
  rw [printer,select,PairGrid.file]
  have each (r : ℕ):(List.range ((H N).eval v)).filterMap (fun j=>if (blueprint N S).value (env v r j 0) m then some ((blueprint N S).value (env v r j 1) m) else none)=group m n s p (n-p) r:=by
    apply (congrArg ((List.range ((H N).eval v)).filterMap ·) (funext (bit_slot N S v m r))).trans
    apply filter_slots
    change _≤(widthT N).eval v+2;rw [width_value];exact group_bound _ _ _ _ _ _ (Nat.sub_le ..)
  change (List.range (s+3)).flatMap (fun r=>(List.range ((H N).eval v)).filterMap (fun j=>if (blueprint N S).value (env v r j 0) m then some ((blueprint N S).value (env v r j 1) m) else none))=_
  simp only [each];exact natural_output m n s

theorem original_result (N S : Term k) (v : Fin k→ℕ) (old : ℤ→Bool) (qs : List (Poly n))
    (dim:N.eval v=n) (size:S.eval v=qs.length) (input_:Bank old (qs.length*polyCells n) 0 qs):
    FamilyFile.result (printer N S) (select N S) v old=format (Tape.summary (reduce n qs)):=by
  rw [result_file,dim,size,interpreted _ _ _ _ _ qs rfl (computed N S v qs old dim size input_),source_result]

def classifier:=printer dimT rowT
def outputSelection:=select dimT rowT

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem printed:∃C d : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤C*(n+qs.length+1)^d ∧
    let M:=FamilyFile.machine classifier outputSelection;let out:=FamilyFile.Home.port (FamilyFile.track classifier outputSelection)
    let A:=FamilyFile.boot classifier outputSelection (parameters n qs.length) (NativeBinary.memory (raw qs))
    let B:=run M A t
    M.table.get (code (read B))=none ∧ B.head out=0 ∧ ∀z b,B.tape out z b=RawWriter.sourceCell (Fields.word (format (Tape.summary (reduce n qs)))) z b:=by
  obtain ⟨C,d,M⟩:=FamilyFile.measured classifier outputSelection
  refine ⟨C,d,?_⟩;intro n qs;let v:=parameters n qs.length;let old:=NativeBinary.memory (raw qs)
  obtain ⟨t,cap,halt,home,output⟩:=M v (n+qs.length) (by intro i;unfold v parameters;split <;>omega) old
  have data:Bank old (qs.length*polyCells n) 0 qs:=by
    intro i j hj
    have bound:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt i.isLt);rw [Nat.succ_mul] at bound
    refine ⟨by omega,?_⟩
    simpa only [Nat.zero_add,entry,List.getElem?_eq_getElem i.isLt,Option.getD_some] using original_bit qs i.val i.isLt j hj
  have bytes:=original_result dimT rowT v old qs rfl rfl data
  change FamilyFile.result classifier outputSelection v old=_ at bytes
  rw [bytes] at output;exact ⟨t,cap,halt,home,output⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Layout
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Layout.printed

