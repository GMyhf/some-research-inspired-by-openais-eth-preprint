import Paper7.MainUniformCloneFile

/-! Dispatch a real index into consecutive intervals in a source file,
including zero-length intervals. Group numbers and local positions are
computed on the tape before the corresponding callback. -/
noncomputable section
namespace Paper7.MainUniform.SumDispatch
open NativeDfsControl NativeDfsControl.Files Numbers
abbrev Item {α:Type} (n:α→ℕ):=Σx,Fin (n x)
def key {α:Type} (s:α→Word) {n:α→ℕ} (i:Item n):Word:=pair (s i.1) (tally i.2.val)
theorem source {α:Type} (s:α→Word) (n:α→ℕ):Computes (key s (n:=n)) (s∘Sigma.fst):=(copy _).computes.first
theorem ordinal {α:Type} (s:α→Word) (n:α→ℕ):N (key s (n:=n)) (fun z=>z.2.val):=(copy _).computes.second
theorem apply_ {α:Type} (s:α→Word) (l r:α→ℕ) (f:(x:α)→(Fin (l x)⊕Fin (r x))→Word) (leftSize:N s l)
    (left:Computes (key s (n:=l)) (fun z=>f z.1 (.inl z.2))) (right:Computes (key s (n:=r)) (fun z=>f z.1 (.inr z.2))):
    Computes (key s (n:=fun x=>l x+r x)) (fun z=>f z.1 (finSumFinEquiv.symm z.2)):=by
  let count:=fun x=>l x+r x
  let tape:=key s (n:=count)
  let flag:=fun z:Item count=>decide (z.2.val<l z.1)
  have old:=source s count;have i:=ordinal s count
  have cap:=old.then_ (leftSize.reindex Sigma.fst)
  apply PermissionBridgeOrdinary.cases_file tape _ flag (lt_ i cap)
  · let X:={z:Item count//flag z=false};let ix:=fun z:X=>(⟨z.val.2.val-l z.val.1,by
        have h:=z.val.2.isLt;change z.val.2.val<l z.val.1+r z.val.1 at h;have low:=of_decide_eq_false z.property;omega⟩:Fin (r z.val.1))
    let a:=fun z:X=>(⟨z.val.1,ix z⟩:Item r)
    have raw:Computes (tape∘Subtype.val (p:=fun z=>flag z=false)) (key s∘a):= (old.reindex Subtype.val).both ((minus i cap).reindex Subtype.val)
    apply (raw.then_ (right.reindex a)).congr;intro z;apply congrArg (f z.val.1);symm
    apply finSumFinEquiv.symm_apply_eq.mpr;apply Fin.ext;change z.val.2.val=l z.val.1+(z.val.2.val-l z.val.1)
    have lo:=of_decide_eq_false z.property;omega
  · let X:={z:Item count//flag z=true};let ix:=fun z:X=>(⟨z.val.2.val,of_decide_eq_true z.property⟩:Fin (l z.val.1))
    let a:=fun z:X=>(⟨z.val.1,ix z⟩:Item l)
    have raw:Computes (tape∘Subtype.val (p:=fun z=>flag z=true)) (key s∘a):=(copy _).computes
    apply (raw.then_ (left.reindex a)).congr;intro z;apply congrArg (f z.val.1);symm
    apply finSumFinEquiv.symm_apply_eq.mpr;apply Fin.ext;rfl
end Paper7.MainUniform.SumDispatch
#print axioms Paper7.MainUniform.SumDispatch.apply_
