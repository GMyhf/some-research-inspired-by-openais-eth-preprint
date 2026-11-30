import Paper7.AlgebraBridgeOrdinaryQueryAppend
import Paper7.AlgebraBridgeOrdinaryWidths

/-! The ordinary binary representation of a one-query plan. Combining
plans multiplies their actual fixed-width binary factors and physically
prints their concatenated request graph. It makes no oracle call. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary.CorePlan
open NativeDfsControl NativeDfsControl.Files MainUniform MainUniform.Numbers
open PermissionBridgeQuery (Query Plan)

def requestWord (p:Option Query):Word:=p.isSome::p.elim [] CoreQuery.raw
def word (N:ℕ) (p:Plan):Word:=pair
  (NativeBinary.encode (width N) (p.factor:FinitePrecision.Word (width N)))
  (requestWord p.request)
def combine (p q:Option Query):Option Query:=match p,q with
  | none,r=>r | r,none=>r | some p,some q=>some (PermissionBridgeQuery.append p q)
def requestSource (p:Option Query×Option Query):Word:=pair (requestWord p.1) (requestWord p.2)

theorem request_some:Computes
    (fun p:Query×Option Query=>requestSource (some p.1,p.2))
    (fun p=>requestWord (combine (some p.1) p.2)):=by
  let src:=fun p:Query×Option Query=>requestSource (some p.1,p.2)
  let out:=fun p:Query×Option Query=>requestWord (combine (some p.1) p.2)
  have flag:Prints src (fun p=>[p.2.isSome]):=(copy src).second.then_
    (NativeDfsLeaf.MaskFile.takeBit (fun p:Query×Option Query=>p.2.isSome)
      (fun p=>p.2.elim [] CoreQuery.raw))
  let L:=fun p:Query=>(p,(none:Option Query))
  let R:=fun p:Query×Query=>(p.1,some p.2)
  apply Computes.partition src out (fun p=>p.2.isSome) flag L R
  · exact (copy (src∘ L)).first.computes
  · have s:Prints (src∘ R) (fun p=>pair (true::CoreQuery.raw p.1) (true::CoreQuery.raw p.2)):=copy _
    have left:=s.first.then_ (dropOne (fun _:Query×Query=>true) (fun p=>CoreQuery.raw p.1))
    have right:=s.second.then_ (dropOne (fun _:Query×Query=>true) (fun p=>CoreQuery.raw p.2))
    exact (left.both right).computes.then_ CoreQuery.original |>.then_
      ((copy (fun p:Query×Query=>CoreQuery.raw (PermissionBridgeQuery.append p.1 p.2))).tag true).computes
  · rintro ⟨p,q⟩
    cases q with
    | none=>exact .inl ⟨p,rfl,rfl⟩
    | some q=>exact .inr ⟨(p,q),rfl,rfl⟩

theorem request_merge:Computes requestSource (fun p=>requestWord (combine p.1 p.2)):=by
  have flag:Prints requestSource (fun p=>[p.1.isSome]):=(copy requestSource).first.then_
    (NativeDfsLeaf.MaskFile.takeBit (fun p:Option Query×Option Query=>p.1.isSome)
      (fun p=>p.1.elim [] CoreQuery.raw))
  let L:=fun p:Option Query=>((none:Option Query),p)
  let R:=fun p:Query×Option Query=>(some p.1,p.2)
  apply Computes.partition requestSource (fun p=>requestWord (combine p.1 p.2))
    (fun p=>p.1.isSome) flag L R
  · apply (copy (requestSource∘ L)).second.computes.congr
    intro p;cases p <;>rfl
  · exact request_some
  · rintro ⟨p,q⟩
    cases p with
    | none=>exact .inl ⟨q,rfl,rfl⟩
    | some p=>exact .inr ⟨(p,q),rfl,rfl⟩

theorem request_dimension:Computes requestWord (fun p=>tally (p.elim 0 Query.n)):=by
  have flag:=NativeDfsLeaf.MaskFile.takeBit (fun p:Option Query=>p.isSome)
    (fun p=>p.elim [] CoreQuery.raw)
  let L:=fun _:Unit=>(none:Option Query)
  let R:=fun p:Query=>some p
  apply Computes.partition requestWord (fun p=>tally (p.elim 0 Query.n))
    Option.isSome flag L R
  · exact (constant (requestWord∘ L) (tally 0)).computes
  · exact (dropOne (fun _:Query=>true) CoreQuery.raw).first.first.computes
  · intro p
    cases p with
    | none=>exact .inl ⟨(),rfl,rfl⟩
    | some p=>exact .inr ⟨p,rfl,rfl⟩

structure MergeJob where
  total:ℕ
  left:Plan
  right:Plan

def MergeJob.raw (p:MergeJob):Word:=pair (tally p.total)
  (pair (word p.total p.left) (word p.total p.right))

theorem merge_file:Computes MergeJob.raw
    (fun p=>word p.total (PermissionBridgeQuery.merge p.left p.right)):=by
  have src:Computes MergeJob.raw MergeJob.raw:=(copy MergeJob.raw).computes
  have left:Words.Out MergeJob.raw (fun p=>width p.total) (fun p=>(p.left.factor:ℤ)):=
    src.second.first.first.congr (fun _=>by simp only [Int.cast_natCast])
  have right:Words.Out MergeJob.raw (fun p=>width p.total) (fun p=>(p.right.factor:ℤ)):=
    src.second.second.first.congr (fun _=>by simp only [Int.cast_natCast])
  have num:=Words.arithmetic MergeJob.raw (fun p=>width p.total)
    (fun p=>(p.left.factor:ℤ)) (fun p=>(p.right.factor:ℤ)) .mul left right
  have request:Computes MergeJob.raw (fun p=>requestWord (combine p.left.request p.right.request)):=
    (src.second.first.second.both src.second.second.second).then_
      (request_merge.reindex (fun p:MergeJob=>(p.left.request,p.right.request)))
  apply (num.both request).congr
  intro p
  simp only [word,PermissionBridgeQuery.merge,Words.operation,Int.cast_mul,Int.cast_natCast,Nat.cast_mul]
  rfl

theorem dimension_file:Computes (fun p:ℕ×Plan=>word p.1 p.2)
    (fun p=>tally (PermissionBridgeQuery.arity p.2)):=
  (copy (fun p:ℕ×Plan=>word p.1 p.2)).second.computes.then_
    (request_dimension.reindex (fun p:ℕ×Plan=>p.2.request))

end Paper7.PermissionBridgeOrdinary.CorePlan
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.request_merge
#print axioms Paper7.PermissionBridgeOrdinary.CorePlan.merge_file
