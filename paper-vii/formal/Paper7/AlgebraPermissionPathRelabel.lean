import Paper7.AlgebraCycleCompletion

/-! Directed spanning paths from two designated endpoints are represented
by their successor permutation with the single closing arc left untested. -/
namespace Paper7.PermissionPathRelabel
open CycleCompletion
open scoped Classical

abbrev Endpoints {X:Type} (G:X→X→Prop) (s t:X):=
  {p:Spanning X // p.val t=s ∧ ∀x,x≠t→G x (p.val x)}

variable {X Y:Type} (e:X≃Y) {G:X→X→Prop} {H:Y→Y→Prop} (s t:X)
  (edges:∀x y,G x y↔H (e x) (e y))

noncomputable def forward (p:Endpoints G s t):Endpoints H (e s) (e t) :=
  ⟨⟨e.permCongr p.val.val,relabel e p.val.property⟩,by simpa using congrArg e p.property.1,by
    intro y ne
    obtain ⟨x,rfl⟩:=e.surjective y
    have out:x≠t:=fun z=>ne (congrArg e z)
    simpa using (edges x (p.val.val x)).mp (p.property.2 x out)⟩

noncomputable def equiv : Endpoints G s t≃Endpoints H (e s) (e t) := by
  let pull (p:Endpoints H (e s) (e t)):Endpoints G s t:=
    ⟨⟨e.symm.permCongr p.val.val,relabel e.symm p.val.property⟩,by simpa using congrArg e.symm p.property.1,by
      intro x ne
      apply (edges ..).mpr
      simpa using p.property.2 (e x) (fun z=>ne (e.injective z))⟩
  exact {toFun:=forward e s t edges,invFun:=pull,
         left_inv:=fun p=>by apply Subtype.ext;apply Subtype.ext;ext x;simp [forward,pull]
         right_inv:=fun p=>by apply Subtype.ext;apply Subtype.ext;ext x;simp [forward,pull]}

#print axioms equiv
end Paper7.PermissionPathRelabel
