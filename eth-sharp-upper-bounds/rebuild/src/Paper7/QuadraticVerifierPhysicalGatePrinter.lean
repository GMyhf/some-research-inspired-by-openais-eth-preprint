import Paper7.QuadraticVerifierPhysicalGateOriginal

namespace Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
open NativeBinary CircuitLanguages CircuitLanguages.Preparation Relativized
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat

def work (W G T B : Term k):Family k:=
  let e:=canonical W G T B
  .seq (firstPass e) (Relay.printer (variableCount e) (arity e))
def choice (W G T B : Term k):FamilyFile.Selection k:=
  let e:=canonical W G T B
  Relay.selection (variableCount e) (arity e)

theorem composed_result (A F : Family k) (s : FamilyFile.Selection k) (v : Fin k→ℕ) (m : ℤ→Bool):
    FamilyFile.result (.seq A F) s v m=FamilyFile.result F s v (rows 0 m (A.rows v)):=by
  simp only [FamilyFile.result,Family.rows,rows_append]

theorem original_rows (W G T B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) (s : Source w g)
    (w_ : W.eval v=w) (g_ : G.eval v=g) (t_ : T.eval v=SelectedIndex.count s.cut) (bits : B.eval v=CircuitEncoding.Code.width w g)
    (read_ : agree (file s.program s.output s.cut).length m (memory (file s.program s.output s.cut))):
    FamilyFile.result (work W G T B) (choice W G T B) v m=Relay.binary (Relay.exchange (Tape.summary (reduce s.dimension s.rows))):=by
  let e:=canonical W G T B
  rw [work,composed_result];apply printer_result
  · change W.eval v+T.eval v=w+SelectedIndex.count s.cut;rw [w_,t_]
  · change T.eval v+1=s.rows.length;rw [t_,s.rows_size]
  · exact prepared W G T B v m s w_ g_ t_ bits read_

def inputWords (s : Source w g):Fin 4→ℕ:=![w,g,SelectedIndex.count s.cut,CircuitEncoding.Code.width w g]
def program4:Family 4:=work (.var 0) (.var 1) (.var 2) (.var 3)
def output4:FamilyFile.Selection 4:=choice (.var 0) (.var 1) (.var 2) (.var 3)
def Source.spelling (s : Source w g):=file s.program s.output s.cut
def Source.budget (s : Source w g):=s.spelling.length+w+SelectedIndex.count s.cut
def Source.records (s : Source w g):=Relay.binary (Relay.exchange (Tape.summary (reduce s.dimension s.rows)))
theorem width_bound (s : Source w g):CircuitEncoding.Code.width w g≤s.spelling.length ∧ g≤s.spelling.length:=by
  have h:=(structure_ s.program s.output s.cut).2.2.2
  change CircuitEncoding.Code.width w g≤(file s.program s.output s.cut).length ∧ g≤(file s.program s.output s.cut).length
  rw [h];unfold bytes
  have z:g≤g*(6+2*CircuitEncoding.Code.width w g):=Nat.le_mul_of_pos_right g (by omega)
  omega

theorem actual4:∃K e : ℕ,∀{w g : ℕ}(s : Source w g),∃t,t≤K*(s.budget+1)^e ∧
    let F:=FamilyFile.machine program4 output4;let C:=FamilyFile.boot program4 output4 (inputWords s) (memory s.spelling)
    let R:=run F C t;let o:=FamilyFile.Home.port (FamilyFile.track program4 output4)
    F.table.get (code (read R))=none ∧ R.head o=0 ∧ ∀z b,R.tape o z b=RawWriter.sourceCell (Fields.word s.records) z b:=by
  obtain ⟨K,e,all_⟩:=FamilyFile.measured program4 output4;refine ⟨K,e,?_⟩
  intro w g s
  have bounds:=width_bound s
  obtain ⟨t,h,halt,at0,out⟩:=all_ (inputWords s) s.budget (by intro i;fin_cases i <;>simp [inputWords,Source.budget] <;>omega) (memory s.spelling)
  have data_:=original_rows (k:=4) (.var 0) (.var 1) (.var 2) (.var 3) (inputWords s) (memory s.spelling) s rfl rfl rfl rfl (fun _ _=>rfl)
  change FamilyFile.result program4 output4 (inputWords s) (memory s.spelling)=s.records at data_
  rw [data_] at out;exact ⟨t,h,halt,at0,out⟩

end Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.GateQueries.actual4
