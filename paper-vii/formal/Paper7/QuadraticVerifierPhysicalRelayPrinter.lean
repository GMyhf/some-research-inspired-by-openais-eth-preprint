import Paper7.QuadraticVerifierPhysicalRelayBytes

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Cuboid Interpreter
open CircuitLanguages CircuitLanguages.Relativized CircuitLanguages.Preparation.CountCompiler CircuitLanguages.Preparation
open CompactOutput QuerySegments

def scan (N S : Term k):=routed N.up.up S.up.up (last k).up (last (k+1))
def plan (N S : Term k):Formula (k+3):=.branch (column k) (.constant 0) (FormulaFootprint.lifted (scan N S).mask) (FormulaFootprint.lifted (scan N S).data)
def columns (N : Term k):=twice ((widthT N).plus (.constant 3))
def printer (N S : Term k):Family k:=.seq (Layout.complete N S) (PairGrid.paint (Walsh.successor S) (columns N) (plan N S))
def selection (N S : Term k):=PairGrid.selection (Walsh.successor S) (columns N) (plan N S)

theorem slot (N S : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (r j : ℕ):
    let n:=N.eval v;let s:=S.eval v;let p:=Layout.actualStage m n s
    (if (plan N S).value (env v r j 0) m then some ((plan N S).value (env v r j 1) m) else none)=(binary (bucket m n s p (n-p) r))[j]?:=by
  let V:=CounterCode.Stmt.Emitter.extend (CounterCode.Stmt.Emitter.extend v r) j
  have tag (h : ℕ):(column k).eval (env v r j h)=h:=(selections v r j h).2.2
  rw [plan,UniformTableau.branch_value,UniformTableau.branch_value,tag,tag]
  simp only [Term.eval,if_true,show (1:ℕ)≠0 by decide,if_false]
  change (if (FormulaFootprint.lifted (scan N S).mask).value (CounterCode.Stmt.Emitter.extend V 0) m then some ((FormulaFootprint.lifted (scan N S).data).value (CounterCode.Stmt.Emitter.extend V 1) m) else none)=_
  rw [FormulaFootprint.lift_value,FormulaFootprint.lift_value]
  change (scan N S).see V m=_
  simpa only [V,Term.lifted,last_at] using selected N.up.up S.up.up (last k).up (last (k+1)) V m

theorem obtained (N S : Term k) (v : Fin k→ℕ) (old : ℤ→Bool):
    let m:=rows 0 old ((Layout.complete N S).rows v)
    FamilyFile.result (printer N S) (selection N S) v old=binary (exchange (Layout.readFile m (N.eval v) (S.eval v) (N.eval v) 0)):=by
  let m:=rows 0 old ((Layout.complete N S).rows v);let n:=N.eval v;let s:=S.eval v;let p:=Layout.actualStage m n s
  rw [printer,selection,PairGrid.file]
  have each (r : ℕ):(List.range ((columns N).eval v)).filterMap (fun j=>if (plan N S).value (env v r j 0) m then some ((plan N S).value (env v r j 1) m) else none)=binary (bucket m n s p (n-p) r):=by
    apply (congrArg ((List.range ((columns N).eval v)).filterMap ·) (funext (slot N S v m r))).trans
    apply filter_slots
    have bound:=bucket_bound m n s p (n-p) r (Nat.sub_le ..)
    rw [size];change _≤((widthT N).eval v+3)+((widthT N).eval v+3);rw [width_value];change 2*(bucket m n s p (n-p) r).length≤(polyCells n+3)+(polyCells n+3);omega
  change (List.range (s+1)).flatMap (fun r=>(List.range ((columns N).eval v)).filterMap (fun j=>if (plan N S).value (env v r j 0) m then some ((plan N S).value (env v r j 1) m) else none))=_
  simp only [each]
  have last:=Layout.final_read m n s n 0 (Nat.zero_add _)
  change Layout.readFile m n s n 0=(if Layout.rejected m n s p then none else some (n-p,Layout.readRows m n s p (n-p))) at last
  rw [last,←groups m n s p (n-p)]
  exact (List.flatMap_assoc ..).symm

def program:=printer dimT rowT
def outputs:=selection dimT rowT
def port:=FamilyFile.Home.port (FamilyFile.track program outputs)
def device:=FamilyFile.machine program outputs
def seed (n s : ℕ) (m : ℤ→Bool):=FamilyFile.boot program outputs (parameters n s) m

theorem original:∃C e : ℕ,∀(n : ℕ) (qs : List (Poly n)),∃t,t≤C*(n+qs.length+1)^e ∧
    let R:=run device (seed n qs.length (NativeBinary.memory (raw qs))) t
    device.table.get (code (read R))=none ∧ R.head port=0 ∧
      ∀z b,R.tape port z b=RawWriter.sourceCell (Fields.word (binary (exchange (Tape.summary (reduce n qs))))) z b:=by
  obtain ⟨C,e,M⟩:=FamilyFile.measured program outputs
  refine ⟨C,e,?_⟩;intro n qs;let v:=parameters n qs.length;let old:=NativeBinary.memory (raw qs)
  obtain ⟨t,cap,halt,home,bytes⟩:=M v (n+qs.length) (by intro i;unfold v parameters;split <;>omega) old
  have bank:Bank old (qs.length*polyCells n) 0 qs:=by
    intro i j hj;have bound:=Nat.mul_le_mul_right (polyCells n) (Nat.succ_le_of_lt i.isLt);rw [Nat.succ_mul] at bound
    refine ⟨by omega,?_⟩
    simpa only [Nat.zero_add,entry,List.getElem?_eq_getElem i.isLt,Option.getD_some] using original_bit qs i.val i.isLt j hj
  have construction:=obtained dimT rowT v old
  let m:=rows 0 old ((Layout.complete dimT rowT).rows v)
  change FamilyFile.result program outputs v old=binary (exchange (Layout.readFile m n qs.length n 0)) at construction
  have observed:=Layout.interpreted m n qs.length 0 n qs rfl (Layout.computed dimT rowT v qs old rfl rfl bank)
  rw [observed,source_result] at construction
  change FamilyFile.result program outputs v old=_ at construction
  rw [construction] at bytes;exact ⟨t,cap,halt,home,bytes⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.original

