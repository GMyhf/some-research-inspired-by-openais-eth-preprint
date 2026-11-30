import Paper7.CircuitLanguageExplicitCandidate
import Paper7.CircuitLanguageTrackDecision

namespace Paper7.CircuitLanguages.Preparation.ExplicitFile
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree ResidueVerdict

noncomputable def flag (exactly : Bool) (s : Shape ℕ) (N : ℕ) (raw : ℤ→Bool):Bool:=by
  classical exact decide (Fit exactly s N ∧ accepted s N raw)

theorem run_candidate (mode : Bool) (s : Shape (Term k)) (N b : Term k) (v : Fin k→ℕ) (raw : ℤ→Bool) (room : N.eval v≤b.eval v):
    Works (N.eval v) (candidate mode s N b) b v raw (flag mode (s.values v) (N.eval v) raw):=by
  classical
  let s':=s.values v
  let lim:=(layout s').assignment+s'.w
  let end_:=(terms s).assignment.plus s.w
  have coord : end_.eval v=lim:=congrArg (·+s.w.eval v) (assignment_value s v)
  let chosen:=if mode then end_ else end_.minus N
  let guard:=if mode then N else .constant 0
  have correct:chosen.eval v=guard.eval v↔Fit mode s' (N.eval v):=by
    cases mode <;>simp only [chosen,guard,Fit,Bool.false_eq_true,if_false,if_true,Term.minus,Term.eval,Bin.eval,
      Nat.sub_eq_zero_iff_le,coord] <;>rfl
  have definition_ : (candidate mode s N b).rows v=(if chosen.eval v=guard.eval v then (tests s N b).rows v else (put b false).rows v):=rfl
  by_cases fits:Fit mode s' (N.eval v)
  · have cap:lim≤N.eval v:=by cases mode <;>simp only [Fit,Bool.false_eq_true,if_false,if_true] at fits
                              · exact fits
                              · exact fits.le
    have ready:(terms s).assignment.eval v+s.w.eval v≤N.eval v:=by change end_.eval v≤_;rw [coord];exact cap
    obtain ⟨bit,done_,ok⟩:=testing s N b v raw ready room
    have yes : bit=flag mode s' (N.eval v) raw:=by apply Bool.eq_iff_iff.mpr;simp only [flag,decide_eq_true_eq];tauto
    intro m data;rw [definition_,if_pos (correct.mpr fits),←yes];exact done_ m data
  · have no : flag mode s' (N.eval v) raw=false:=by simp [flag,fits]
    intro m data
    rw [definition_,if_neg (fun h=>fits (correct.mp h)),no];exact constant (N.eval v) b v raw false m data

inductive Axis | w | g | width
def setAxis (s : Shape α) (i : Axis) (v : α):Shape α:=
  match i with | .w=>{s with w:=v} | .g=>{s with g:=v} | .width=>{s with B:=v}
def axes:List Axis:=[.w,.g,.width]
def zero_ (z : α):Shape α:=⟨z,z,z⟩

def search (mode : Bool) : List Axis→{j : ℕ}→Term j→Term j→Shape (Term j)→Family j
  | [],_,N,b,s=>candidate mode s N b
  | i::is,_,N,b,s=>any (next N) b (search mode is N.up (next b.up) (setAxis (s.map Term.up) i (ResidueSlices.index _)))
noncomputable def searchValue (mode : Bool) (N : ℕ) (raw : ℤ→Bool):List Axis→Shape ℕ→Bool
  | [],s=>flag mode s N raw
  | i::is,s=>(List.range (N+1)).any (fun n=>searchValue mode N raw is (setAxis s i n))

theorem search_ok (mode : Bool) (ls : List Axis) {j : ℕ} (N b : Term j) (s : Shape (Term j))
    (v : Fin j→ℕ) (raw : ℤ→Bool) (cap : N.eval v≤b.eval v):
    Works (N.eval v) (search mode ls N b s) b v raw (searchValue mode (N.eval v) raw ls (s.values v)):=by
  induction ls generalizing j with
  | nil=>exact run_candidate mode s N b v raw cap
  | cons i is ih=>
    apply alternatives _ (next N) b v raw cap;intro n _
    let t:=setAxis (s.map Term.up) i (ResidueSlices.index j)
    have coord:t.values (extend v n)=setAxis (s.values v) i n:=by
      cases i <;>simp only [t,setAxis,Shape.map,Shape.values,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have room:N.up.eval (extend v n)≤(next b.up).eval (extend v n):=by change _≤b.up.eval (extend v n)+1;rw [Term.lifted,Term.lifted];omega
    simpa only [Term.lifted,coord] using ih N.up (next b.up) t (extend v n) room

def verifierProgram (mode : Bool):Family 1:=
  let N:Term 1:=.var 0
  copyBack (search mode axes N N (zero_ (.constant 0))) N (.constant 0)

theorem search_answer (mode : Bool) (x : Input):
    FamilyDecision.answer (verifierProgram mode) x=true ↔ ∃s : Shape ℕ,
      Fit mode s x.1 ∧ accepted s x.1 (Streaming.sym false (Fields.bits x)):=by
  classical
  let N:Term 1:=.var 0
  let v:Fin 1→ℕ:=fun _=>x.1
  let raw:=Streaming.sym false (Fields.bits x)
  let bit:=searchValue mode x.1 raw axes (zero_ 0)
  have all_:=search_ok mode axes N N (zero_ (.constant 0)) v raw le_rfl
  have final_:Works x.1 (verifierProgram mode) (.constant 0) v raw bit:=by
    apply back;intro m data;exact ⟨(all_ m data).1,fun j h=>by change j<0 at h;omega⟩
  rw [show FamilyDecision.answer (verifierProgram mode) x=bit from (final_ raw (fun _ _=>rfl)).1]
  simp only [bit,axes,zero_,searchValue,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,setAxis,flag,decide_eq_true_eq]
  constructor
  · rintro ⟨w,_,g,_,B,_,fit,yes⟩;exact ⟨⟨w,g,B⟩,fit,yes⟩
  · rintro ⟨s,fit,yes⟩
    have cap:(layout s).assignment+s.w≤x.1:=by cases mode <;>first | exact fit | exact (show _=_ from fit).le
    obtain ⟨len,_,w,g,B⟩:=dimensions s
    exact ⟨s.w,by omega,s.g,by omega,s.B,by omega,fit,yes⟩

end Paper7.CircuitLanguages.Preparation.ExplicitFile
#print axioms Paper7.CircuitLanguages.Preparation.ExplicitFile.search_answer


