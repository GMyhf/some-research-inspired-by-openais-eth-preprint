import Paper7.CircuitLanguageResidueCandidate
import Paper7.CircuitLanguageTrackDecision

/-! A fixed template enumerates all five candidate lengths on the raw
input, reuses the same work cells, and returns its actual bit to cell zero. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueSearch
open ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree
open ResiduePositions ResidueVerdict

inductive Axis | d | a | b | c | n
def putAxis (q : Shape α) (i : Axis) (x : α):Shape α:=
  match i with
  | .d=>{q with d:=x} | .a=>{q with a:=x} | .b=>{q with b:=x}
  | .c=>{q with c:=x} | .n=>{q with n:=x}
def initial (z : α):Shape α:=⟨z,z,z,z,z⟩
def axes:List Axis:=[.d,.a,.b,.c,.n]

def code (V : Verifier) (c e k : ℕ) : (ls : List Axis)→{j : ℕ}→Term j→Term j→Shape (Term j)→Family j
  | [],_,N,b,q=>ResidueCandidate.candidate V c e k q N b
  | i::is,_,N,b,q=>any (next N) b (code V c e k is N.up (next b.up) (putAxis (q.map Term.up) i (ResidueSlices.index _)))

def value (V : Verifier) (c e k : ℕ) (raw : ℤ→Bool) (N : ℕ) : List Axis→Shape ℕ→Bool
  | [],q=>ResidueCandidate.valid V c e k q N raw
  | i::is,q=>(List.range (N+1)).any (fun h=>value V c e k raw N is (putAxis q i h))

theorem evaluated (V : Verifier) (c e k : ℕ) (raw : ℤ→Bool) (ls : List Axis) {j : ℕ}
    (N b : Term j) (q : Shape (Term j)) (v : Fin j→ℕ) (cap : N.eval v≤b.eval v) :
    Works (N.eval v) (code V c e k ls N b q) b v raw (value V c e k raw (N.eval v) ls (q.values v)):=by
  induction ls generalizing j with
  | nil=>exact ResidueCandidate.tested V c e k q N b v raw cap 
  | cons i is ih=>
    apply alternatives _ (next N) b v raw cap;intro h _
    let q':=putAxis (q.map Term.up) i (ResidueSlices.index j)
    have same : q'.values (extend v h)=putAxis (q.values v) i h:=by
      cases i <;> simp only [q',putAxis,Shape.map,Shape.values,Term.lifted,ResidueSlices.index,Term.eval,extend,Fin.lastCases_last]
    have room : N.up.eval (extend v h)≤(next b.up).eval (extend v h):=by
      change _≤b.up.eval (extend v h)+1;rw [Term.lifted,Term.lifted];omega
    simpa only [Term.lifted,same] using ih N.up (next b.up) q' (extend v h) room

def bounded (q : Shape ℕ) (N : ℕ):Prop:=q.d≤N ∧ q.a≤N ∧ q.b≤N ∧ q.c≤N ∧ q.n≤N
theorem some_iff (V : Verifier) (c e k N : ℕ) (raw : ℤ→Bool):
    value V c e k raw N axes (initial 0)=true ↔ ∃s : Shape ℕ,bounded s N ∧ ResidueCandidate.valid V c e k s N raw=true:=by
  simp only [axes,value,List.any_eq_true,List.mem_range,Nat.lt_succ_iff,putAxis,initial]
  constructor
  · rintro ⟨d,hd,a,ha,b,hb,r,hr,n,hn,hit⟩
    exact ⟨⟨d,a,b,r,n⟩,⟨hd,ha,hb,hr,hn⟩,hit⟩
  · rintro ⟨⟨d,a,b,r,n⟩,⟨hd,ha,hb,hr,hn⟩,hit⟩
    exact ⟨d,hd,a,ha,b,hb,r,hr,n,hn,hit⟩

def program (V : Verifier) (c e k : ℕ):Family 1:=
  let N:Term 1:=.var 0
  copyBack (code V c e k axes N N (initial (.constant 0))) N (.constant 0)

theorem answer (V : Verifier) (c e k : ℕ) (x : Input):
    FamilyDecision.answer (program V c e k) x=value V c e k (Streaming.sym false (Fields.bits x)) x.1 axes (initial 0):=by
  let N:Term 1:=.var 0
  let v:Fin 1→ℕ:=fun _=>x.1
  let m:=Streaming.sym false (Fields.bits x)
  let bit:=value V c e k m x.1 axes (initial 0)
  have fresh:=evaluated V c e k m axes N N (initial (.constant 0)) v le_rfl
  have last_ : Works x.1 (program V c e k) (.constant 0) v m bit:=by
    apply back;intro p data
    exact ⟨(fresh p data).1,fun i hi=>by change i<0 at hi;omega⟩
  exact (last_ m (fun _ _=>rfl)).1

end Paper7.CircuitLanguages.Preparation.ResidueSearch
#print axioms Paper7.CircuitLanguages.Preparation.ResidueSearch.answer

