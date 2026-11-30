import Paper7.AlgebraBridgeOrdinaryFinite

/-! A computed flag branches to a typed ordinary callee. Only the
selected branch has to satisfy its source predicate. The flag and
the original file are really written before the fixed dispatcher runs. -/
noncomputable section
namespace Paper7.PermissionBridgeOrdinary
open NativeDfsControl NativeDfsControl.Files

theorem cases_file {α:Type} (s out:α→Word) (b:α→Bool)
    (flag:Computes s (fun x=>[b x]))
    (no:Computes (s∘Subtype.val (p:=fun x=>b x=false)) (out∘Subtype.val))
    (yes:Computes (s∘Subtype.val (p:=fun x=>b x=true)) (out∘Subtype.val)):
    Computes s out:=by
  let ctx:=fun x=>pair [b x] (s x)
  let L:Type:={x:α//b x=false}
  let R:Type:={x:α//b x=true}
  let l:L→α:=Subtype.val
  let r:R→α:=Subtype.val
  have left:Computes (ctx∘l) (out∘l):=(copy (ctx∘l)).computes.second.then_ no
  have right:Computes (ctx∘r) (out∘r):=(copy (ctx∘r)).computes.second.then_ yes
  have split_:Computes ctx out:=by
    apply Computes.partition ctx out b (copy ctx).first l r left right
    intro x
    cases h:b x with
    | false=>exact .inl ⟨⟨x,h⟩,rfl,rfl⟩
    | true=>exact .inr ⟨⟨x,h⟩,rfl,rfl⟩
  exact (flag.both (copy s).computes).then_ split_

end Paper7.PermissionBridgeOrdinary
#print axioms Paper7.PermissionBridgeOrdinary.cases_file
