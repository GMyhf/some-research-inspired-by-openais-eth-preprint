import Paper7.DNNFOriginalMachineProjection

/-! The actual finite opcode tape factors through an explicit erased
grammar consisting of tree branches, bag lengths, and clause lengths.
In particular equal shapes use byte-for-byte equal code independently
of every name and sign in the original file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer OrdinaryScan BitRows BitStream WordSimulation DefinitionalCNF
open WordSimulation.MultiTape

def emptyRows (sizes : List ℕ) : CNF Unit := sizes.map (fun n=>List.replicate n ((),false))

def erased (s : Shape V) : Shape Unit := renameShape (fun _=>()) s

theorem erased_shape (s : Shape V) (a : ℕ) (f : List Bool→ℕ→Fin a→I) :
    shapePins a f (erased s)=shapePins a f s := by
  induction s generalizing f with
  | bag b=>simp [erased,renameShape,shapePins]
  | attach l r hl hr=>
    exact congrArg₂ Shape.attach (hl (fun path=>f (false::path))) (hr (fun path=>f (true::path)))

theorem series_eq {n k : ℕ} (h : n=k) (f : Fin n→List (Cell P)) (g : Fin k→List (Cell P))
    (eq : ∀j,f j=g (Fin.cast h j)) : series n f=series k g := by
  subst k
  exact congrArg (series n) (funext eq)

theorem erased_nodes (s : Shape V) (a : ℕ) (f : List Bool→ℕ→Fin a→I) :
    nodes a (erased s) f=nodes a s f := by
  induction s generalizing f with
  | bag b=>
    apply congrArg (fun xs=>Sum.inl true::Sum.inl true::xs)
    apply series_eq (by simp)
    intro j
    rfl
  | attach l r hl hr=>
    change _::_::(nodes a (erased l) _++nodes a (erased r) _)=_
    rw [hl,hr]
    rfl

theorem blank_pins (F : CNF V) (a : ℕ) :
    formulaPins a (emptyRows (F.map List.length))=formulaPins a F := by
  apply List.ext_getElem
  · simp [formulaPins,emptyRows]
  · intro r h₁ h₂
    simp only [formulaPins,List.getElem_ofFn]
    apply List.ext_getElem
    · simp [emptyRows]
    · intro j h₃ h₄
      simp only [List.getElem_ofFn]

theorem blank_cells (F : CNF V) (a : ℕ) :
    formulaCells a (emptyRows (F.map List.length))=formulaCells a F := by
  apply series_eq (by simp [emptyRows])
  intro r
  apply series_eq (by simp [emptyRows])
  intro j
  rfl

theorem erased_cells (s : Shape V) (F : CNF V) (a : ℕ) :
    cells (erased s) (emptyRows (F.map List.length)) a=cells s F a := by
  simp only [cells,erased_nodes,blank_cells]

def scheduleCore (m n w : ℕ) (tree : Shape (BitRows.Name (SourcePin (addressWidth (m+n))) (addressWidth (m+n))))
    (forms : List (List (Signed (SourcePin (addressWidth (m+n))) (addressWidth (m+n)))))
    (xs : List (Cell (SourcePin (addressWidth (m+n))))) (prune : Bool) :=
  let P:=originalPlan tree (rawSite w tree forms)
  let C:=withConstants (Block.seq P.compile (compiler m n P.layout.count w prune))
  Flat.masked C (port xs) (xs.length+1) (descriptors (addressWidth m) (P.layout.count*2^w*5))

def schedule (m n w : ℕ) (tree : Shape Unit) (sizes : List ℕ) (prune : Bool) :=
  let a:=addressWidth (m+n)
  let forms:=emptyRows sizes
  scheduleCore m n w (fixedShape a tree) (formulaPins a forms) (cells tree forms a) prune

theorem schedule_exact (m n w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool) :
    schedule m n w (erased s) (F.map List.length) prune=code m n w s F prune := by
  unfold schedule
  change scheduleCore m n w (shapePins _ SourcePin.bag (erased s)) _ _ _=
    scheduleCore m n w (fixedShape _ s) (formulaPins _ F) (cells s F _) prune
  rw [erased_shape,blank_pins,erased_cells]
  rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.schedule_exact
