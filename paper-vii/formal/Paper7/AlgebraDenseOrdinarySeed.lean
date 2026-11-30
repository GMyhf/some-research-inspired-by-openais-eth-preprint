import Paper7.AlgebraDenseOrdinaryFresh
import Paper7.NativeValueTotalFile

/-! A fixed ordinary machine builds an allowed cycle of more than 2d
vertices. Every round scans its real banks, inserts the selected vertex,
and records its counter. The loop has 2d+1 rounds and linear-size files
in the original matrix input. -/
noncomputable section
namespace Paper7.PermissionDenseOrdinary
open Finset Equiv PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers

namespace State
theorem raw_bound {p:Instance} (s:State p):s.raw.length≤10*(p.raw.length+1):=by
  have shape:p.raw.length=2*p.degree+2*p.graph.n+p.graph.n*p.graph.n+2:=by
    simp only [Instance.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,GraphFile.size]
    omega
  have value:s.raw.length=2*p.raw.length+2*s.tip.val+4*p.graph.n+p.graph.n*p.graph.n+4:=by
    simp only [raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,table_size,GraphFile.size,successor]
    omega
  have tip:=s.tip.isLt
  omega

theorem point_file:Computes Instance.raw (fun p=>(point p).raw):=by
  have src:Computes Instance.raw Instance.raw:=(copy Instance.raw).computes
  have dim:N Instance.raw (fun p=>p.graph.n):=src.second.first
  let mctx:=fun z:Σp:Instance,Fin p.graph.n=>pair z.1.raw (tally z.2.val)
  have ms:Computes mctx mctx:=(copy mctx).computes
  have members:Computes mctx (fun z=>[(point z.1).members z.2]):=by
    apply (equals ms.second (const mctx 0)).congr
    intro z
    simp only [members,point,List.mem_singleton]
    congr 2
    apply propext
    exact ⟨fun h=>Fin.ext h,fun h=>congrArg Fin.val h⟩
  let gctx:=fun z:Σp:Instance,Fin p.graph.n×Fin p.graph.n=>
    pair z.1.raw (pair (tally z.2.1.val) (tally z.2.2.val))
  have gs:Computes gctx gctx:=(copy gctx).computes
  have cells:Computes gctx (fun z=>[(point z.1).successor.edge z.2.1 z.2.2]):=by
    apply (equals gs.second.first gs.second.second).congr
    intro z
    simp [successor,point,Fin.val_inj]
  exact src.both ((const Instance.raw 0).both
    ((table_write Instance.raw (fun p=>p.graph.n) (fun p=>(point p).members) dim members).both
      (GraphFile.write Instance.raw (fun p=>(point p).successor) dim cells)))
end State

namespace Seed
def count (p:Instance):ℕ:=2*p.degree+1
def Valid (p:Instance) (k:ℕ) (s:State p):Prop:=
  s.count=k+1 ∧ s.PathGood ∧ (0<k→s.CycleGood)

def states (p:Instance):(k:ℕ)→k≤count p→{s:State p // Valid p k s}
  | 0,_=>⟨State.point p,State.point_count p,State.point_good p,by intro h;omega⟩
  | k+1,h=>
    let old:=states p k (by omega)
    let job:Fresh:=⟨p,old.val,old.property.2.1,by
      have card:=old.property.1
      have room:=p.room
      dsimp only [count] at h
      omega⟩
    ⟨job.result,by
      refine ⟨?_,?_,fun _=>job.result_good⟩
      · rw [job.result_count,old.property.1]
      · exact fun x hx _=>job.result_good x hx⟩

def next (p:Instance) (k:Fin (count p)):Fresh:=
  ⟨p,(states p k.val (Nat.le_of_lt k.isLt)).val,
    (states p k.val (Nat.le_of_lt k.isLt)).property.2.1,by
      have card:=(states p k.val (Nat.le_of_lt k.isLt)).property.1
      have room:=p.room
      have h:=k.isLt
      dsimp only [count] at h
      omega⟩

theorem next_state (p:Instance) (k:Fin (count p)):
    (next p k).result=(states p (k.val+1) k.isLt).val:=rfl

def state (p:Instance) (k:ℕ):Word:=
  if h:k≤count p then pair (tally k) (states p k h).val.raw else []
def result (p:Instance):State p:=(states p (count p) le_rfl).val

theorem result_good (p:Instance):(result p).CycleGood:=
  (states p (count p) le_rfl).property.2.2 (by dsimp only [count];omega)
theorem result_big (p:Instance):2*p.degree<(result p).count:=by
  change 2*p.degree<(states p (count p) le_rfl).val.count
  rw [(states p (count p) le_rfl).property.1]
  dsimp only [count]
  omega

theorem original:Computes Instance.raw (fun p=>(result p).raw):=by
  have src:Computes Instance.raw Instance.raw:=(copy Instance.raw).computes
  have cnt:N Instance.raw count:=plus (mul (const Instance.raw 2) src.first) (const Instance.raw 1)
  have begin_:Prints Instance.raw (fun p=>state p 0):=by
    apply (NativeValueOracle.Capped.totalize ((const Instance.raw 0).both State.point_file)).congr
    intro p
    simp only [state,Nat.zero_le,dif_pos,states]
  have end_:Prints (fun p=>state p (count p)) (fun p=>(result p).raw):=by
    have read_:Prints (fun p=>pair (tally (count p)) (result p).raw) (fun p=>(result p).raw):=(copy _).second
    simpa only [state,le_refl,dif_pos,result] using read_
  let ctx:=fun z:Σp:Instance,Fin (count p)=>
    pair (tally z.2.val) (states z.1 z.2.val (Nat.le_of_lt z.2.isLt)).val.raw
  have all_:Computes ctx ctx:=(copy ctx).computes
  have index:N ctx (fun z=>z.2.val+1):=plus all_.first (const ctx 1)
  have total:N ctx (fun z=>count z.1):=all_.second.first.then_ (cnt.reindex Sigma.fst)
  have go:Computes ctx (fun z=>(next z.1 z.2).result.raw):=
    all_.second.then_ (Fresh.original.reindex (fun z:Σp:Instance,Fin (count p)=>next z.1 z.2))
  have flag:Computes ctx (fun z=>[decide (z.2.val+1=count z.1)]):=equals index total
  have step:Computes (fun z:Σp:Instance,Fin (count p)=>state z.1 z.2.val)
      (fun z=>decide (z.2.val+1=count z.1)::state z.1 (z.2.val+1)):=by
    have computed:Computes ctx (fun z=>[decide (z.2.val+1=count z.1)]++
        pair (tally (z.2.val+1)) (next z.1 z.2).result.raw):=flag.append (index.both go)
    have result_:Computes ctx
        (fun z=>decide (z.2.val+1=count z.1)::state z.1 (z.2.val+1)):=computed.congr (by
      intro z
      simp only [List.singleton_append,state,dif_pos (Nat.succ_le_iff.mpr z.2.isLt),next_state])
    exact result_.source_congr (by
      intro z
      simp only [ctx,state,Nat.le_of_lt z.2.isLt,dif_pos])
  apply Loops.bounded Instance.raw (fun p=>(result p).raw) count state
    (fun p=>by dsimp only [count];omega) 13 1 ?_ 1 1 ?_ begin_ end_ step
  · intro p k hk
    have sz:=(states p k hk).val.raw_bound
    have deg:2*p.degree+1≤p.raw.length+1:=by
      simp only [Instance.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate]
      omega
    simp only [state,hk,dif_pos,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one]
    change k≤2*p.degree+1 at hk
    omega
  · intro p
    simp only [count,Instance.raw,NativeDfsLeaf.Product.pair_size,tally,List.length_replicate,pow_one,Nat.one_mul]
    omega

end Seed
end Paper7.PermissionDenseOrdinary
#print axioms Paper7.PermissionDenseOrdinary.Seed.result_good
#print axioms Paper7.PermissionDenseOrdinary.Seed.original
