import Paper7.WordMultiTapeCounterAppend
import Paper7.WordMultiTapeCounterStream

/-! Counter control cannot inspect the output tape. The exact appended
segment of a run can be retained with an arbitrary prior output, and
its length is bounded by the counted number of transitions. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt
def withOut (s : Store Z k) (xs : List Z) : Store Z k:={s with out:=xs}

theorem Does.rebase {c : Stmt Z k} {s t : Store Z k} (h : Does c s n t) :
    ∃added,t.out=s.out++added ∧ added.length≤n ∧ ∀xs, Does c (withOut s xs) n (withOut t (xs++added)):=by
  induction h with
  | skip s=>exact ⟨[],by simp,by simp,fun xs=>by rw [List.append_nil];exact Does.skip _⟩
  | inc s i=>exact ⟨[],by simp,by simp,fun xs=>by rw [List.append_nil];exact Does.inc _ _⟩
  | dec s i=>exact ⟨[],by simp,by simp,fun xs=>by rw [List.append_nil];exact Does.dec _ _⟩
  | emit s x=>exact ⟨[x],rfl,le_rfl,fun _=>Does.emit _ _⟩
  | seq _ _ ia ib=>
    obtain ⟨a,ea,ha,ra⟩:=ia;obtain ⟨b,eb,hb,rb⟩:=ib
    refine ⟨a++b,by rw [eb,ea,List.append_assoc],by rw [List.length_append];omega,?_⟩
    intro xs;rw [←List.append_assoc];exact Does.seq (ra xs) (rb (xs++a))
  | yes zero _ ih=>
    obtain ⟨a,e,h,r⟩:=ih;exact ⟨a,e,by omega,fun xs=>Does.yes zero (r xs)⟩
  | no nonzero _ ih=>
    obtain ⟨a,e,h,r⟩:=ih;exact ⟨a,e,by omega,fun xs=>Does.no nonzero (r xs)⟩
  | stop h=>exact ⟨[],by simp,by simp,fun xs=>by rw [List.append_nil];exact Does.stop h⟩
  | again nonzero _ _ ia ib=>
    obtain ⟨a,ea,ha,ra⟩:=ia;obtain ⟨b,eb,hb,rb⟩:=ib
    refine ⟨a++b,by rw [eb,ea,List.append_assoc],by rw [List.length_append];omega,?_⟩
    intro xs;rw [←List.append_assoc];exact Does.again nonzero (ra xs) (rb (xs++a))

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt
namespace Paper7.WordSimulation.MultiTape.CounterCode.Fold
open Stmt
theorem Pass.emissions {f : X→Stmt Z k} {s t : Store Z k} {xs : List X} {n : ℕ} (h : Pass f s xs n t) :
    ∃added,t.out=s.out++added ∧ added.length≤n:=by
  induction h with
  | nil=>exact ⟨[],(List.append_nil _).symm,le_rfl⟩
  | cons one _ ih=>
    obtain ⟨a,ea,ha,_⟩:=one.rebase;obtain ⟨b,eb,hb⟩:=ih
    exact ⟨a++b,by rw [eb,ea,List.append_assoc],by rw [List.length_append];omega⟩
theorem Pass.output_length {f : X→Stmt Z k} {s t : Store Z k} {xs : List X} {n : ℕ} (h : Pass f s xs n t) :
    s.out.length≤t.out.length ∧ t.out.length≤s.out.length+n:=by
  obtain ⟨a,e,lim⟩:=h.emissions;rw [e,List.length_append];omega

end Paper7.WordSimulation.MultiTape.CounterCode.Fold
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Does.rebase
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Fold.Pass.output_length
