import Paper7.AlgebraCoreOrdinaryUpdate
import Paper7.NativeValueTotalFile

/-! Complete ordinary greedy embedding, including an empty core.
The only source fields are the two actual graph matrices, the fixed
arena bank, the protected endpoints and the degree bound. -/
noncomputable section
namespace Paper7.PermissionCoreOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace Embedding
def states (p:Problem):(k:ℕ)→k≤p.core.n→{s:State p // s.done=k}
  | 0,_=>⟨State.initial p,rfl⟩
  | k+1,h=>
    let old:=states p k (by omega)
    let job:Step:=⟨p,old.val,by rw [old.property];omega⟩
    ⟨job.result,by change old.val.done+1=k+1;rw [old.property]⟩

def next (p:Problem) (k:Fin p.core.n):Step:=
  ⟨p,(states p k.val (Nat.le_of_lt k.isLt)).val,by
    rw [(states p k.val (Nat.le_of_lt k.isLt)).property]
    exact k.isLt⟩
theorem next_state (p:Problem) (k:Fin p.core.n):
    (next p k).result=(states p (k.val+1) k.isLt).val:=rfl

def state (p:Problem) (k:ℕ):Word:=
  if h:k≤p.core.n then (states p k h).val.raw else []
def result (p:Problem):State p:=(states p p.core.n le_rfl).val
theorem done (p:Problem):(result p).done=p.core.n:=(states p p.core.n le_rfl).property

def injection (p:Problem):Fin p.core.n↪Fin p.host.n:=
  ⟨(result p).assign,fun x y eq=>(result p).inj x y ((done p).symm ▸ x.isLt)
    ((done p).symm ▸ y.isLt) eq⟩
theorem placed (p:Problem) (x:Fin p.core.n):
    injection p x∈p.arena ∧ injection p x≠p.first ∧ injection p x≠p.last ∧
      p.host.edge p.first (injection p x)=false:=
  (result p).placed x ((done p).symm ▸ x.isLt)
theorem avoids (p:Problem) (x y:Fin p.core.n) (edge:p.core.edge x y=true):
    p.host.edge (injection p x) (injection p y)=false:=
  (result p).allowed x y ((done p).symm ▸ x.isLt) ((done p).symm ▸ y.isLt) edge

theorem positive:Computes (fun p:{p:Problem // 0<p.core.n}=>p.val.raw)
    (fun p=>(result p.val).raw):=by
  let P:={p:Problem // 0<p.core.n}
  let src:=fun p:P=>p.val.raw
  have begin_:Prints src (fun p=>state p.val 0):=by
    apply (NativeValueOracle.Capped.totalize (State.initial_file.reindex Subtype.val)).congr
    intro p
    simp only [Function.comp_apply,state,Nat.zero_le,dif_pos,states]
  have end_:Prints (fun p:P=>state p.val p.val.core.n) (fun p=>(result p.val).raw):=by
    simpa only [state,le_refl,dif_pos,result] using copy (fun p:P=>(result p.val).raw)
  let ctx:=fun z:Σp:P,Fin p.val.core.n=>(states z.1.val z.2.val (Nat.le_of_lt z.2.isLt)).val.raw
  have all_:Computes ctx ctx:=(copy ctx).computes
  have index:N ctx (fun z=>z.2.val+1):=by
    apply (plus (State.done_file all_) (const ctx 1)).congr
    intro z
    dsimp only
    rw [(states z.1.val z.2.val (Nat.le_of_lt z.2.isLt)).property]
  have total:N ctx (fun z=>z.1.val.core.n):=(State.core_file all_).first
  have go:Computes ctx (fun z=>(next z.1.val z.2).result.raw):=
    Step.original.reindex (fun z:Σp:P,Fin p.val.core.n=>next z.1.val z.2)
  have flag:=equals index total
  have step:Computes (fun z:Σp:P,Fin p.val.core.n=>state z.1.val z.2.val)
      (fun z=>decide (z.2.val+1=z.1.val.core.n)::state z.1.val (z.2.val+1)):=by
    have output_:Computes ctx
        (fun z=>decide (z.2.val+1=z.1.val.core.n)::state z.1.val (z.2.val+1)):=
      (flag.append go).congr (by
        intro z
        simp only [List.singleton_append,state,dif_pos (Nat.succ_le_iff.mpr z.2.isLt),next_state])
    exact output_.source_congr (by intro z;simp only [ctx,state,Nat.le_of_lt z.2.isLt,dif_pos])
  apply Loops.bounded src (fun p=>(result p.val).raw) (fun p=>p.val.core.n)
    (fun p=>state p.val) (fun p=>p.property) 6 1 ?_ 1 1 ?_ begin_ end_ step
  · intro p k hk
    simpa only [state,hk,dif_pos,pow_one] using (states p.val k hk).val.raw_bound
  · intro p
    have core:=p.val.core_le
    have h:p.val.host.n≤p.val.raw.length:=by
      simp only [Problem.raw,NativeDfsLeaf.Product.pair_size,GraphFile.size]
      omega
    change p.val.core.n≤1*(p.val.raw.length+1)^1
    simp only [Nat.one_mul,pow_one]
    omega

theorem original:Computes Problem.raw (fun p=>(result p).raw):=by
  have src:Computes Problem.raw Problem.raw:=(copy Problem.raw).computes
  have flag:=lt_ (const Problem.raw 0) src.second.first.first
  let L:=fun p:{p:Problem // p.core.n=0}=>p.val
  let R:=fun p:{p:Problem // 0<p.core.n}=>p.val
  apply Computes.partition Problem.raw (fun p=>(result p).raw) (fun p=>decide (0<p.core.n))
    (NativeValueOracle.Capped.totalize flag) L R
  · apply (State.initial_file.reindex L).congr
    intro p
    change (State.initial p.val).raw=(result p.val).raw
    have h:p.val.core.n=0:=p.property
    have zero (k:ℕ) (bound:k≤p.val.core.n) (eq:k=0):
        (states p.val k bound).val=State.initial p.val:=by subst k;rfl
    exact congrArg State.raw (zero p.val.core.n le_rfl h).symm
  · exact positive
  · intro p
    by_cases h:p.core.n=0
    · exact Or.inl ⟨⟨p,h⟩,rfl,by simp only [h,lt_self_iff_false,decide_false]⟩
    · have pos:0<p.core.n:=Nat.pos_of_ne_zero h
      exact Or.inr ⟨⟨p,pos⟩,rfl,by simp only [pos,decide_true]⟩

theorem matrix:Computes Problem.raw (fun p=>(result p).matrix.raw):=State.matrix_file original

end Embedding
end Paper7.PermissionCoreOrdinary
#print axioms Paper7.PermissionCoreOrdinary.Embedding.avoids
#print axioms Paper7.PermissionCoreOrdinary.Embedding.matrix
