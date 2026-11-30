import Paper7.OrdinaryMenuShapeFilling
import Paper7.OrdinaryMenuWireLabels

/-! At every original and filler half-wire ordinal the source's complete
row and column words are determined by the old graph and public clock.
This is the labelled input of the in-class rank/select packing. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.LiteralFiles.Shape

def oldTags (g:LabelFiles.Graph) (right:Bool):List ℕ:=List.ofFn (fun i:Fin g.E=>
  if right then g.tag (Fin.natAdd g.V (g.y i)) else g.tag ((g.x i).castAdd g.B))

def freshTags (d:FillFiles.Data) (right:Bool):List ℕ:=List.ofFn (fun i:Fin (d.fresh*2)=>
  let z:=finProdFinEquiv.symm i
  (FillFiles.Data.unitLabel right (finTwoEquiv z.2) ⟨d,z.1⟩).val)

def tags (p:Formula) (b:Bool):List ℕ:=List.ofFn (fun i:Fin (baselineWidth p)=>(writtenLabel b ⟨p,i⟩).val)

private theorem append_banks {m n:ℕ} (f:Fin (m+n)→ℕ) (g:Fin m→ℕ) (k:Fin n→ℕ)
    (left:∀i:Fin m,f (i.castAdd n)=g i) (right:∀i:Fin n,f (Fin.natAdd m i)=k i):
    List.ofFn f=List.ofFn g++List.ofFn k:=by
  rw [List.ofFn_add]
  exact congrArg₂ List.append (congrArg List.ofFn (funext left)) (congrArg List.ofFn (funext right))

theorem tag_source (p:Formula) (b:Bool):tags p b=oldTags (old p) b++freshTags (fill p) b:=by
  apply append_banks (m:=M0 p) (n:=freshTotal p)
  · intro i
    cases b with
    |false=>exact (congrArg Fin.val (old_edge false p i)).trans (tag_left ⟨p,i⟩).symm
    |true=>exact (congrArg Fin.val (old_edge true p i)).trans (tag_right ⟨p,i⟩).symm
  · exact fun i=>congrArg Fin.val (fresh_edge b p i)

theorem full_classes (p q:Formula) (same:old p=old q) (level:lam p=lam q) (b:Bool):tags p b=tags q b:=by
  have fil:fill p=fill q:=(filling_source p).trans ((congrArg₂ filling same level).trans (filling_source q).symm)
  exact (tag_source p b).trans ((congrArg₂ List.append (congrArg (fun g=>oldTags g b) same)
    (congrArg (fun f=>freshTags f b) fil)).trans (tag_source q b).symm)

#print axioms tag_source
#print axioms full_classes
end Paper7.OrdinaryMenuPublic.LiteralFiles.Shape
