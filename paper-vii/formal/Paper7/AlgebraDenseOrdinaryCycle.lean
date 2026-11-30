import Paper7.AlgebraDenseOrdinarySeed
import Paper7.AlgebraDenseOrdinaryVisit

/-! Complete ordinary construction of an allowed spanning cycle.
The seed and every subsequent visit run on their actual binary files.
There is one fixed finite-control machine, polynomial in the original
unary-degree and adjacency-matrix input, with no supplied ordering. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace Cycle
def Valid (p:Instance) (k:ℕ) (s:State p):Prop:=
  s.CycleGood ∧ 2*p.degree<s.count ∧ ∀v:Fin p.graph.n,v.val<k→v∈s.order

def states (p:Instance):(k:ℕ)→k≤p.graph.n→{s:State p // Valid p k s}
  | 0,_=>⟨Seed.result p,Seed.result_good p,Seed.result_big p,by intro v h;omega⟩
  | k+1,h=>
    let old:=states p k (by omega)
    let job:Visit:=⟨p,old.val,old.property.1,old.property.2.1,⟨k,h⟩⟩
    ⟨job.result,job.result_good,job.result_big,by
      intro v hv
      apply (job.result_members v).mpr
      by_cases eq:v.val=k
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr (old.property.2.2 v (by omega))⟩

def next (p:Instance) (k:Fin p.graph.n):Visit:=
  ⟨p,(states p k.val (Nat.le_of_lt k.isLt)).val,
    (states p k.val (Nat.le_of_lt k.isLt)).property.1,
    (states p k.val (Nat.le_of_lt k.isLt)).property.2.1,k⟩

theorem next_state (p:Instance) (k:Fin p.graph.n):
    (next p k).result=(states p (k.val+1) k.isLt).val:=rfl

def state (p:Instance) (k:ℕ):Word:=
  if h:k≤p.graph.n then pair (tally k) (states p k h).val.raw else []
def result (p:Instance):State p:=(states p p.graph.n le_rfl).val

theorem result_good (p:Instance):(result p).CycleGood:=(states p p.graph.n le_rfl).property.1
theorem result_members (p:Instance) (v:Fin p.graph.n):v∈(result p).order:=
  (states p p.graph.n le_rfl).property.2.2 v v.isLt

def permutation (p:Instance):CycleCompletion.Spanning (Fin p.graph.n):=
  ⟨(result p).order.formPerm,by
    have eq:{x | x∈(result p).order}=Set.univ:=by ext x;simp only [Set.mem_setOf_eq,Set.mem_univ,iff_true];exact result_members p x
    exact eq ▸ (result p).nodup.isCycleOn_formPerm⟩

theorem allowed (p:Instance) (v:Fin p.graph.n):p.graph.edge v ((permutation p).val v)=false:=by
  have h:=result_good p v (result_members p v)
  simpa only [Instance.bad,mem_filter,mem_univ,true_and,Bool.not_eq_true] using h

theorem original:Computes Instance.raw (fun p=>(result p).raw):=by
  have begin_:Prints Instance.raw (fun p=>state p 0):=by
    apply (NativeValueOracle.Capped.totalize ((const Instance.raw 0).both Seed.original)).congr
    intro p
    simp only [state,Nat.zero_le,dif_pos,states]
  have end_:Prints (fun p=>state p p.graph.n) (fun p=>(result p).raw):=by
    have read_:Prints (fun p=>pair (tally p.graph.n) (result p).raw) (fun p=>(result p).raw):=(copy _).second
    simpa only [state,le_refl,dif_pos,result] using read_
  let ctx:=fun z:Σp:Instance,Fin p.graph.n=>
    pair (tally z.2.val) (states z.1 z.2.val (Nat.le_of_lt z.2.isLt)).val.raw
  have all_:Computes ctx ctx:=(copy ctx).computes
  have index:N ctx (fun z=>z.2.val+1):=plus all_.first (const ctx 1)
  have total:N ctx (fun z=>z.1.graph.n):=State.dimension_file all_.second
  have go:Computes ctx (fun z=>(next z.1 z.2).result.raw):=
    (all_.second.both all_.first).then_ (Visit.original.reindex (fun z:Σp:Instance,Fin p.graph.n=>next z.1 z.2))
  have flag:Computes ctx (fun z=>[decide (z.2.val+1=z.1.graph.n)]):=equals index total
  have step:Computes (fun z:Σp:Instance,Fin p.graph.n=>state z.1 z.2.val)
      (fun z=>decide (z.2.val+1=z.1.graph.n)::state z.1 (z.2.val+1)):=by
    have computed:Computes ctx (fun z=>[decide (z.2.val+1=z.1.graph.n)]++
        pair (tally (z.2.val+1)) (next z.1 z.2).result.raw):=flag.append (index.both go)
    have result_:Computes ctx
        (fun z=>decide (z.2.val+1=z.1.graph.n)::state z.1 (z.2.val+1)):=computed.congr (by
      intro z
      simp only [List.singleton_append,state,dif_pos (Nat.succ_le_iff.mpr z.2.isLt),next_state])
    exact result_.source_congr (by
      intro z
      simp only [ctx,state,Nat.le_of_lt z.2.isLt,dif_pos])
  apply Loops.bounded Instance.raw (fun p=>(result p).raw) (fun p=>p.graph.n) state
    Instance.positive 13 1 ?_ 1 1 ?_ begin_ end_ step
  · intro p k hk
    change k≤p.graph.n at hk
    have sz:=(states p k hk).val.raw_bound
    have dim:p.graph.n≤p.raw.length:=by
      simp only [Instance.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,GraphFile.size]
      omega
    simp only [state,hk,dif_pos,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one]
    omega
  · intro p
    simp only [Instance.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,GraphFile.size,pow_one,Nat.one_mul]
    omega

theorem matrix:Computes Instance.raw (fun p=>(result p).successor.raw):=State.successor_file original

end Cycle
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Cycle.allowed
#print axioms Paper7.PermissionDenseOrdinary.Cycle.matrix
