import Paper7.CircuitRaceStorage
import Paper7.CircuitOracleLanguage
import Paper7.CircuitWilliamsHardwire

/-! Binary nondeterministic branching on the same physical two-track,
two-sided tapes as the ordinary and oracle machines. Every live table
row has two actions. A missing alternate action repeats the first. -/
namespace Paper7.WilliamsHierarchy
open WordSimulation.MultiTape ReductionLanguages CircuitLanguages
open CircuitLanguages.Preparation NativeDfsControl.Files

structure Program where
  D : Decider
  alternate : Machine D.q D.k 2
namespace Program
def row (p:Program) (i:Fin (2^(p.D.q+p.D.k*2))) (b:Bool):Option (Action p.D.q p.D.k 2):=
  p.D.machine.table[i].map (fun a=>if b then p.alternate.table[i].getD a else a)
def select (p:Program) (b:Bool):Decider:=⟨p.D.q,p.D.k,⟨Vector.ofFn (fun i=>p.row i b)⟩,p.D.control,p.D.accept⟩
def halt (p:Program) (s:Config p.D.q p.D.k 2):Prop:=p.D.stopped s
theorem stop_select (p:Program) (b:Bool) (s:Config p.D.q p.D.k 2):(p.select b).stopped s↔p.halt s:=by
  change (Vector.ofFn (fun i=>p.row i b))[(code (read s)).val]=none ↔ _
  rw [Vector.getElem_ofFn];exact Option.map_eq_none_iff
def advance (p:Program) (s:Config p.D.q p.D.k 2) (b:Bool):Config p.D.q p.D.k 2:=step (p.select b).machine s
def follow (p:Program) (s:Config p.D.q p.D.k 2):List Bool→Config p.D.q p.D.k 2
  | []=>s
  | b::bs=>p.follow (p.advance s b) bs
theorem follow_append (p:Program) (s:Config p.D.q p.D.k 2) (v w:List Bool):
    p.follow s (v++w)=p.follow (p.follow s v) w:=by
  induction v generalizing s with|nil=>rfl|cons b v ih=>exact ih (p.advance s b)
theorem padding (p:Program) (s:Config p.D.q p.D.k 2) (stop:p.halt s) (w:List Bool):p.follow s w=s:=by
  induction w with
  | nil=>rfl
  | cons b w ih=>change p.follow (step _ _) w=s;rw [halted _ _ ((p.stop_select b s).mpr stop)];exact ih

def observed (p:Program) (x:Input) (v:List Bool):Config p.D.q p.D.k 2:=p.follow (p.D.initial x) v
def accepts (p:Program) (x:Input) (v:List Bool):Prop:=
  p.halt (p.observed x v) ∧ (p.observed x v).register p.D.accept=true
instance (p:Program) (x:Input) (v:List Bool):Decidable (p.accepts x v):=by
  unfold accepts halt Decider.stopped
  let r:=p.D.machine.table[code (read (p.observed x v))]
  letI : Decidable (r=none):=decidable_of_iff (r.isNone=true) Option.isNone_iff_eq_none
  change Decidable (r=none ∧ _);infer_instance
def acceptsWithin (p:Program) (x:Input) (t:ℕ):Prop:=∃v:Fin t→Bool,p.accepts x (List.ofFn v)
instance (p:Program) (x:Input) (t:ℕ):Decidable (p.acceptsWithin x t):=by unfold acceptsWithin;infer_instance
def Decides (p:Program) (L:Language) (T:ℕ→ℕ):Prop:=∀x:Input,
  (∀v:Fin (T x.1)→Bool,p.halt (p.observed x (List.ofFn v))) ∧
  (p.acceptsWithin x (T x.1)↔L x)
theorem early (p:Program) (x:Input) (t:ℕ) (w:List Bool) (small:w.length≤t) (run:p.accepts x w):p.acceptsWithin x t:=by
  let v:=w++List.replicate (t-w.length) false
  have len:v.length=t:=by dsimp [v];rw [List.length_append,List.length_replicate];omega
  let f:=fun i:Fin t=>v[i.val]'(i.isLt.trans_le len.ge)
  have ident:List.ofFn f=v:=by apply List.ext_getElem <;>simp [f,len]
  refine ⟨f,?_⟩;rw [ident];unfold accepts observed at run ⊢
  rw [show v=w++List.replicate (t-w.length) false from rfl,p.follow_append,p.padding _ run.1];exact run
def deterministic (D:Decider):Program:=⟨D,D.machine⟩
theorem deterministic_select (D:Decider) (b:Bool):((deterministic D).select b).machine=D.machine:=by
  have same:(Vector.ofFn (fun i=>(deterministic D).row i b))=D.machine.table:=by
    apply Vector.ext;intro i hi;rw [Vector.getElem_ofFn]
    change (D.machine.table[i].map (fun a=>if b then D.machine.table[i].getD a else a))=_
    cases v:D.machine.table[i] <;>cases b <;>rfl
  exact (congrArg Machine.mk same).trans (by cases D.machine;rfl)
theorem deterministic_follow (D:Decider) (s:Config D.q D.k 2) (w:List Bool):
    (deterministic D).follow s w=run D.machine s w.length:=by
  induction w generalizing s with
  | nil=>rfl
  | cons b w ih=>
    rw [follow,ih,advance,deterministic_select,List.length_cons,Nat.add_comm,run_add];rfl
theorem deterministic_decides (D:Decider) (L:Language) (T:ℕ→ℕ) (ok:DecidesWithin D L T):
    (deterministic D).Decides L T:=by
  intro x;obtain ⟨stop,val⟩:=clocked_answer D L T ok x
  have h (v:Fin (T x.1)→Bool):(deterministic D).observed x (List.ofFn v)=run D.machine (D.initial x) (T x.1):=by
    rw [observed,deterministic_follow,List.length_ofFn];rfl
  refine ⟨fun v=>by rw [h];exact stop,?_⟩
  constructor
  · rintro ⟨v,_,yes⟩;rw [h] at yes;exact val.mp yes
  · intro yes;exact ⟨fun _=>false,by rw [h];exact stop,by rw [h];exact val.mpr yes⟩
end Program

def NTIME (L:Language) (T:ℕ→ℕ):Prop:=∃p:Program,p.Decides L T
def NEXP (L:Language):Prop:=∃a d:ℕ,NTIME L (fun n=>2^(a*(n+1)^d))
def NE (L:Language):Prop:=∃a:ℕ,NTIME L (fun n=>2^(a*(n+1)))
def circuitAt (L:Language) (n:ℕ) (c:CircuitEncoding.Circuit (Fin n)):Prop:=∀x:Fin n→Bool,c.eval x=true↔L ⟨n,x⟩
def Ppoly (L:Language):Prop:=∃a d:ℕ,∀n:ℕ,∃c:CircuitEncoding.Circuit (Fin n),c.gates≤a*(n+1)^d ∧ circuitAt L n c
def EwithNP (L:Language):Prop:=∃A:Word→Bool,NP (fun x=>A (List.ofFn x.2)=true) ∧
  ∃q k a:ℕ,∃M:Relativized.Machine q k,Relativized.DecidesWithin M A L (fun n=>2^(a*(n+1)))
def HardExponent (L:Language) (ε:ℝ):Prop:=
  ∀N:ℕ,∃n≥N,∀c:CircuitEncoding.Circuit (Fin n),circuitAt L n c→(2:ℝ)^(ε*n)<c.gates
end Paper7.WilliamsHierarchy
#print axioms Paper7.WilliamsHierarchy.Program.deterministic_decides
#print axioms Paper7.WilliamsHierarchy.Program.early
