import Paper7.AlgebraBridgeOrdinaryCoreTerminal

/-! The no-query branch is a fixed ordinary machine. An unaccepted
graph returns unknown, while a completely resolved graph returns its
actual saved binary factor. It invokes no numerical evaluator. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Plan known)

structure NoJob where
  total:ℕ
  value:Option ℕ

namespace NoJob
def raw (p:NoJob):Word:=false::pair (tally p.total) (optionalWord p.total (p.value.map known))
def result (p:NoJob):Word:=reply (width p.total) p.value

theorem original:Computes raw result:=by
  have body:Prints raw (fun p=>pair (tally p.total) (optionalWord p.total (p.value.map known))):=
    dropOne (fun _:NoJob=>false) (fun p=>pair (tally p.total) (optionalWord p.total (p.value.map known)))
  have flag:Prints raw (fun p=>[p.value.isSome]):=by
    apply (body.second.then_ (NativeDfsLeaf.MaskFile.takeBit
      (fun p:NoJob=>(p.value.map known).isSome)
      (fun p=>(p.value.map known).elim [] (word p.total)))).congr
    intro p
    cases p.value <;>rfl
  let L:=fun N:ℕ=>(⟨N,none⟩:NoJob)
  let R:=fun p:ℕ×ℕ=>(⟨p.1,some p.2⟩:NoJob)
  apply Computes.partition raw result (fun p=>p.value.isSome) flag L R
  · have n:N (raw ∘ L) id:=(body.reindex L).first.computes
    have w:N (raw ∘ L) width:=plus (mul n (plus n (const (raw ∘ L) 2))) (const (raw ∘ L) 2)
    have zero:=Words.nat_word (raw ∘ L) width (fun _=>0) (fun _=>Nat.two_pow_pos _)
      w (const (raw ∘ L) 0)
    apply ((constant (raw ∘ L) [false]).computes.append zero).congr
    intro p
    simp only [result,L,reply,Option.isSome_none,Option.getD_none,Int.cast_zero,Nat.cast_zero,
      List.cons_append,List.nil_append,Function.comp_apply]
  · have bits:Prints (raw ∘ R) (fun p=>word p.1 (known p.2)):=
      (body.reindex R).second.then_ (dropOne (fun _:ℕ×ℕ=>true) (fun p=>word p.1 (known p.2)))
    exact (bits.first.tag true).computes
  · rintro ⟨N,v⟩
    cases v with
    | none=>exact .inl ⟨N,rfl,rfl⟩
    | some k=>exact .inr ⟨(N,k),rfl,rfl⟩

end NoJob

def stateSource (p:ℕ×Option Plan):Word:=pair (tally p.1) (optionalWord p.1 p.2)

theorem requested_flag:Prints stateSource (fun p=>[(p.2.bind Plan.request).isSome]):=by
  have flag:Prints stateSource (fun p=>[p.2.isSome]):=
    (copy stateSource).second.then_ (NativeDfsLeaf.MaskFile.takeBit
      (fun p:ℕ×Option Plan=>p.2.isSome) (fun p=>p.2.elim [] (word p.1)))
  let L:=fun N:ℕ=>(N,(none:Option Plan))
  let R:=fun p:ℕ×Plan=>(p.1,some p.2)
  apply partition stateSource (fun p=>[(p.2.bind Plan.request).isSome])
    (fun p=>p.2.isSome) flag L R
  · exact constant (stateSource ∘ L) [false]
  · have plan_:Prints (stateSource ∘ R) (fun p=>word p.1 p.2):=
      (copy (stateSource ∘ R)).second.then_ (dropOne (fun _:ℕ×Plan=>true) (fun p=>word p.1 p.2))
    exact plan_.second.then_ (NativeDfsLeaf.MaskFile.takeBit (fun p:ℕ×Plan=>p.2.request.isSome)
      (fun p=>p.2.request.elim [] CoreQuery.raw))
  · rintro ⟨N,p⟩
    cases p with
    | none=>exact .inl ⟨N,rfl,rfl⟩
    | some p=>exact .inr ⟨(N,p),rfl,rfl⟩

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.NoJob.original
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.requested_flag
