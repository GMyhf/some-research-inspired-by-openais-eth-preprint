import Paper7.AlgebraPermissionHighPieces

/-! A closed concatenation is wired into the actual immutable CNF by
one chosen positive pin per loopless arc. The vertex relabeling may be
any bijection to the physical machine's vertex names. -/
namespace Paper7.PermissionHighWiring
open HCSwitch CopyCuts PermissionBalancedCut PermissionHighPieces PermissionPathRelabel PermissionBridgeCycles
open CycleCompletion
open scoped Classical
noncomputable section
variable {N K:ℕ}(A:Piece)(e:A.V≃Fin N)(root:Fin N)(copy:Fin K)

def bits (p:Edge N):Bool:=closed A (e.symm p.val.1) (e.symm p.val.2)

def reindex : Cycles (closed A)≃{f:Spanning (Fin N)//∀v,closed A (e.symm v) (e.symm (f.val v))=true}:=
  {toFun:=fun p=>⟨⟨e.permCongr p.val.val,relabel e p.val.property⟩,by
     intro v;obtain ⟨x,rfl⟩:=e.surjective v;simpa only [Equiv.symm_apply_apply,Equiv.permCongr_apply] using p.property x⟩
   invFun:=fun p=>⟨⟨e.symm.permCongr p.val.val,relabel _ p.val.property⟩,fun x=>by
     simpa only [Equiv.permCongr_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using p.property (e x)⟩
   left_inv:=fun p=>by apply Subtype.ext;apply Subtype.ext;ext x;simp
   right_inv:=fun p=>by apply Subtype.ext;apply Subtype.ext;ext x;simp}

theorem count (large:2≤N):value root copy (bits A e) .soft=paths A:=by
  let B:=bits A e
  have eq:countCNF root (positivePins copy B)=
      Nat.card {f:Spanning (Fin N)//∀v,closed A (e.symm v) (e.symm (f.val v))=true}:=by
    apply PermissionCoreModels.count root (positivePins copy B) (fun x y=>closed A (e.symm x) (e.symm y)=true) large
    intro p;constructor
    · intro all;simpa only [positivePins,if_pos rfl] using all copy
    · intro ok j;unfold positivePins;split;exact ok;rfl
  exact eq.trans ((Nat.card_congr (reindex A e)).symm.trans (Nat.card_congr (closure A)).symm)

#print axioms reindex
#print axioms count
end
end Paper7.PermissionHighWiring
