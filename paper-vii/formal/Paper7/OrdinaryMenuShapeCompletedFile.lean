import Paper7.OrdinaryMenuPermissionLinearMarkers

/-! In the full, linearly padded chronological formula the old literals
keep their named positions. Every appended clause is the singleton at its
actual fresh ordinal and has the same polarity throughout the sign cube. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
open DefinitionalCNF OrdinaryPermissions OrdinaryMenuCore.Padded

def names {X:Type} (label:X→ℕ) (F:CNF X):List (List ℕ):=F.map (fun row=>row.map (fun x=>label x.1))
private theorem rename_names {X Y:Type} (label:Y→ℕ) (f:X→Y) (F:CNF X):
    names label (rename f F)=names (label∘f) F:=by
  simp only [names,rename,List.map_map,Function.comp_def]

def enlarged {n k:ℕ} : Fin n⊕Fin k→ℕ:=fun x=>(finSumFinEquiv x).val

def freshRows (n k:ℕ):List (List ℕ):=List.ofFn (fun i:Fin k=>[n+i.val])

private theorem joined_rows {n k:ℕ} (F:CNF (Fin n)) (s:Fin k→Bool):
    names enlarged (host F s)=names Fin.val F++freshRows n k:=by
  change names enlarged (rename (Sum.inl (β:=Fin k)) F++rename (Sum.inr (α:=Fin n)) (unitRows s))=_
  rw [show ∀(U V:CNF (Fin n ⊕ Fin k)), names enlarged (U++V)=names enlarged U++names enlarged V from fun U V=>List.map_append,
    rename_names,rename_names]
  apply congrArg (List.append (names Fin.val F))
  simp only [names,unitRows,List.map_ofFn,List.map_cons,List.map_nil,Function.comp_def]
  rfl

abbrev placed (p:Formula):=fixed p.F (rows p) (cols p) (completionOrder (h:=blocks p) p.F (rows p) (cols p)).name
def wires (p:Formula):=names enlarged (host p.F (placed p))

theorem completed (p:Formula):wires p=table p++freshRows p.n (forcedWord p).length:=by
  unfold wires
  rw [joined_rows]
  change _=names Fin.val p.F++freshRows p.n (List.ofFn (placed p)).length
  rw [List.length_ofFn]

end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw
open OrdinaryMenuPublic OrdinaryMenuPublic.LiteralFiles

theorem fixed_topology (j z:Job) (same:j.d=z.d):
    Shape.wires (formula j)=Shape.wires (formula z) ∧ Shape.forcedWord (formula j)=Shape.forcedWord (formula z):=by
  obtain ⟨n,old⟩:=shape j z same
  have units:=(markers j z same).2
  exact ⟨(Shape.completed _).trans ((congrArg₂ List.append old (congrArg₂ Shape.freshRows n
    (congrArg List.length units))).trans (Shape.completed _).symm),units⟩

#print axioms fixed_topology
end Paper7.OrdinaryMenuDiagonal.PermissionRaw
