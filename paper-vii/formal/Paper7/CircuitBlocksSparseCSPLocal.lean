import Paper7.CircuitBlocksSparseCSPReadFile
import Paper7.CircuitBlocksDeployedEntries
import Paper7.CircuitBlocksHybridEntries

noncomputable section
namespace Paper7.CircuitBlocks.SparseCSP
open Boundary Boundary.Source Boundary.Deployment Boundary.BlockEntry
open NativeDfsControl NativeDfsControl.Files CircuitEncoding
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local instance] Classical.propDecidable

structure Problem where
  shape : Shape
  archive : Files.Word
  eval : Predicates shape
abbrev Problem.x (p:Problem):=p.shape
def Problem.given (p:Problem):Hybrid.Given:=⟨p.x.partition,p.archive⟩
abbrev Problem.source (p:Problem):=p.given.source

def Problem.call (p:Problem) (j:Fin p.x.v) (xs:Files.Word):=pair p.archive (pair (tally j.val) xs)
def Evaluates (p:Problem) (D:Decider) (o:Fin D.k) (T W:ℕ):Prop:=
  ∀(j:Fin p.x.v) (xs:Files.Word),xs.length=(p.x.scope j).length→∃t≤T,
    FileCall.Returns D o (Fields.word (p.call j xs)) (Fields.word [p.eval j xs]) t W

structure Job where
  problem : Problem
  σ : Fin problem.x.partition.M→Bool
  i : Fin (problem.x.partition.L+problem.x.partition.R)
abbrev Job.p (q:Job):=q.problem
abbrev Job.x (q:Job):=q.p.x
def Job.question (q:Job):Question:=⟨q.x.partition,q.σ,q.i⟩
abbrev Job.spins (q:Job):=q.question.spins
def Job.old (q:Job):=q.p.given.query q.σ q.i
def Job.result (q:Job):=false::q.x.mag q.p.eval q.i q.spins
abbrev Active:={q:Job//q.i.val<q.x.v}
abbrev Inactive:={q:Job//¬q.i.val<q.x.v}
def Active.name (c:Active):Fin c.val.x.v:=⟨c.val.i.val,c.property⟩
def Active.block (c:Active):=c.val.x.predicateBlock c.name
def Active.spin (c:Active):Fin (arity c.val.x.owners c.val.x.program c.block)→Bool:=bits c.val.spins
def Active.args (c:Active):=c.val.x.ordered c.name (fun q=>c.spin (portOrder c.val.x.owners c.val.x.program _ q))

theorem active_spins (c:Active) : c.val.spins=List.ofFn c.spin := by
  have inside:c.val.i.val<c.val.x.b:=c.property.trans_le (Nat.le_add_right ..)
  let z:=c.val.question
  have got:=selected_block z inside
  change z.spins=List.ofFn (bits z.spins)
  rw [got,bits_ofFn]

theorem owner_iff (x:Shape) (i:Fin x.w) : Nonempty (x.tree.incidence (x.variableBlock i)) ↔ x.Used i := by
  constructor
  · rintro ⟨a⟩
    rcases incidence_hit x _ a with same|⟨j,_,bad⟩
    · exact (variable_injective x same) ▸ (x.port.symm a.val.1).property
    · exact (different x i j bad.symm).elim
  · intro seen
    let n:x.UsedName:=⟨i,seen⟩
    let s:ActivePair x.owners x.program:=⟨(.inl i,x.variableBlock i),(on_port x n _).mpr (Or.inl rfl)⟩
    obtain ⟨p,e⟩:=(pairs_bijective x.owners x.program).surjective s
    exact ⟨⟨p,congrArg (fun q:ActivePair x.owners x.program=>q.val.2) e⟩⟩

theorem absent_owner (q:Job) (i:Fin q.x.w) (id_:q.i.val=(q.x.variableBlock i).val) : q.spins=[] ↔ ¬q.x.Used i := by
  have yes : q.i.val<q.x.b:=id_ ▸ (q.x.variableBlock i).isLt
  have eq : (⟨q.i.val,yes⟩:Fin q.x.b)=q.x.variableBlock i := Fin.ext id_
  have ar := (dimensions q.x.owners q.x.program (q.x.variableBlock i)).1
  have count:=congrArg List.length (selected_block q.question yes)
  change q.spins.length=(List.ofFn (fun k=>q.σ (blockEdge q.x.owners q.x.program ⟨q.i.val,yes⟩ k))).length at count
  rw [List.length_ofFn,eq,←ar] at count
  rw [←List.length_eq_zero_iff,count,←owner_iff]
  exact ⟨fun h z=>by letI:=z;exact (Nat.ne_of_gt (Fintype.card_pos (α:=q.x.tree.incidence (q.x.variableBlock i)))) h,
    fun h=>by letI:IsEmpty (q.x.tree.incidence (q.x.variableBlock i)):=not_nonempty_iff.mp h;exact Fintype.card_eq_zero⟩

def other (q:Job) : ℕ := if q.i.val<q.x.v+q.x.w then (if q.spins=[] then 2 else 1)
  else if q.i.val<q.x.b then 1 else (equality q.spins).toNat

theorem inactive_amount (c:Inactive) : c.val.x.amount c.val.p.eval c.val.i c.val.spins=other c.val := by
  let q:=c.val
  by_cases hi:q.i.val<q.x.b
  · rw [Shape.amount,dif_pos hi,Shape.atBlock]
    let u:Fin (q.x.w+1):=⟨q.i.val-q.x.v,by dsimp [Shape.b] at hi;omega⟩
    have np:=c.property
    change ¬q.i.val<q.x.v at np
    have e:(⟨q.i.val,hi⟩:Fin q.x.b)=Fin.natAdd q.x.v u:=Fin.ext (by change q.i.val=q.x.v+(q.i.val-q.x.v);omega)
    rw [e,Shape.table,Fin.addCases_right]
    by_cases v:q.i.val<q.x.v+q.x.w
    · let i:Fin q.x.w:=⟨u.val,by dsimp [u];omega⟩
      have ueq:u=i.castSucc:=Fin.ext rfl
      have o:q.i.val=(q.x.variableBlock i).val:=congrArg Fin.val e
      rw [ueq,Shape.scalar,Fin.lastCases_castSucc,other,if_pos v]
      by_cases used_:q.x.Used i
      · rw [if_pos used_,if_neg (fun nil=>(absent_owner q i o).mp nil used_)];rfl
      · rw [if_neg used_,if_pos ((absent_owner q i o).mpr used_)];rfl
    · have last_:u=Fin.last q.x.w:=Fin.ext (by change q.i.val-q.x.v=q.x.w;dsimp [Shape.b] at hi;omega)
      rw [last_,Shape.scalar,Fin.lastCases_last,other,if_neg v,if_pos hi];rfl
  · have beyond : ¬q.i.val<q.x.v+q.x.w := fun h=>hi (by change q.i.val<q.x.v+(q.x.w+1);omega)
    rw [Shape.amount,dif_neg hi,other,if_neg beyond,if_neg hi]

theorem active_result (c:Active) : c.val.result=[false,false,c.val.p.eval c.name c.args] := by
  let q:=c.val
  have inside:q.i.val<q.x.b:=c.property.trans_le (Nat.le_add_right ..)
  have eq:(⟨q.i.val,inside⟩:Fin q.x.b)=c.block:=Fin.ext rfl
  change false::(BitStream.low 2 (q.x.amount q.p.eval q.i q.spins) []).reverse=_
  rw [Shape.amount,dif_pos inside,Shape.atBlock,eq,Active.block,Shape.predicateBlock,Shape.table,Fin.addCases_left,Int.toNat_natCast]
  change false::(BitStream.low 2 (q.p.eval c.name c.args).toNat []).reverse=_
  cases q.p.eval c.name c.args <;> rfl

end Paper7.CircuitBlocks.SparseCSP
#print axioms Paper7.CircuitBlocks.SparseCSP.inactive_amount
#print axioms Paper7.CircuitBlocks.SparseCSP.active_result
