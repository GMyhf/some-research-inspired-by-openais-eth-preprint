import Paper7.DNNFOriginalPublicRawPackets

/-! The ordinary source codec follows a fixed finite control between
tree markers, bag words, clause markers, and literal fields. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open OrdinarySource DefinitionalCNF

inductive Mode where | tree | kind | bag | formula | clause | done deriving DecidableEq
inductive Event : Mode→Packet a→Mode→Prop where
  | branch : Event .tree (.pair false) .tree
  | leaf : Event .tree (.pair true) .bag
  | endTree : Event .tree (.single false) .formula
  | name (f) : Event .bag (.name f) .bag
  | endBag : Event .bag (.single false) .tree
  | row : Event .formula (.single true) .clause
  | endFormula : Event .formula (.single false) .done
  | literal (f s) : Event .clause (.literal f s) .clause
  | endClause : Event .clause (.single false) .formula

inductive Sequence : Mode→List (Packet a)→Mode→Prop where
  | nil (m) : Sequence m [] m
  | cons : Event m p n→Sequence n ps t→Sequence m (p::ps) t

theorem Sequence.join (x : Sequence m xs n) (y : Sequence n ys t) : Sequence m (xs++ys) t := by
  induction x with | nil=>exact y | cons p _ ih=>exact .cons p (ih y)

theorem Sequence.all (m : Mode) (ps : List (Packet a)) (every : ∀p∈ps,Event m p m) : Sequence m ps m:=by
  induction ps with
  | nil=>exact .nil m
  | cons p ps ih=>exact .cons (every p List.mem_cons_self) (ih (fun x h=>every x (List.mem_cons_of_mem _ h)))

theorem tree_legal (s : Shape V) (f : List Bool→ℕ→Fin a→Bool) : Sequence .tree (tree s f) .tree:=by
  induction s generalizing f with
  | bag b=>
    have names : Sequence .bag (List.ofFn (fun i : Fin b.length=>Packet.name (f [] i.val))) .bag:=by
      apply Sequence.all
      intro p h;obtain ⟨i,rfl⟩:=List.mem_ofFn.mp h;exact .name _
    exact .cons .leaf (names.join (.cons .endBag (.nil _)))
  | attach l r hl hr=>exact .cons .branch ((hl (fun p=>f (false::p))).join (hr (fun p=>f (true::p))))

theorem row_legal {F : CNF V} (r : Fin F.length) (f : ℕ→ℕ→Fin a→Bool) (s : ℕ→ℕ→Bool) :
    Sequence .formula (row r f s) .formula:=by
  have lits : Sequence .clause (List.ofFn (fun j : Fin (F.get r).length=>Packet.literal (f r j) (s r j))) .clause:=by
    apply Sequence.all
    intro p h;obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h;exact .literal .. 
  exact .cons .row (lits.join (.cons .endClause (.nil _)))

theorem formula_legal (F : CNF V) (f : ℕ→ℕ→Fin a→Bool) (s : ℕ→ℕ→Bool) : Sequence .formula (formula F f s) .done:=by
  have concat (x : List (List (Packet a))) (good : ∀p∈x,Sequence .formula p .formula) : Sequence .formula x.flatten .formula:=by
    induction x with
    | nil=>exact .nil _
    | cons y ys ih=>exact (good y List.mem_cons_self).join (ih (fun z h=>good z (List.mem_cons_of_mem _ h)))
  apply Sequence.join _ (.cons .endFormula (.nil _))
  apply concat
  intro z h;obtain ⟨r,rfl⟩:=List.mem_ofFn.mp h;exact row_legal r f s

theorem legal {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) : Sequence .tree (data s F) .done:=
  (tree_legal s _).join (.cons .endTree (formula_legal F _ _))

theorem tree_tags (s : Shape V) (f : List Bool→ℕ→Fin a→Bool) : (tree s f).map tag=Geometry.tree s:=by
  induction s generalizing f with
  | bag b=>simp [tree,tag,Geometry.tree,List.map_ofFn,Function.comp_def,List.ofFn_const]
  | attach l r hl hr=>simp [tree,tag,Geometry.tree,hl,hr]

theorem row_tags {F : CNF V} (r : Fin F.length) (f : ℕ→ℕ→Fin a→Bool) (s : ℕ→ℕ→Bool) :
    (row r f s).map tag=Geometry.row (F.get r).length:=by simp [row,tag,Geometry.row,List.map_ofFn,Function.comp_def,List.ofFn_const]

theorem actual_tags {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) :
    (data s F).map tag=Geometry.grammar (erased s) (F.map List.length) := by
  rw [Geometry.grammar,Geometry.tree_erased]
  simp only [data,List.map_append,List.map_cons,tree_tags,tag,formula,List.map_flatten,List.map_ofFn,List.map_nil,Function.comp_def,row_tags]
  congr 2
  rw [List.flatMap_map]
  change _=(F.map (fun c=>Geometry.row c.length)).flatten++[.single false]
  have e : F.map (fun c=>Geometry.row c.length)=List.ofFn (fun i=>Geometry.row (F.get i).length):=by
    simpa only [List.map_ofFn,Function.comp_def] using congrArg (List.map (fun c : Clause (Fin m)=>Geometry.row c.length)) (List.ofFn_get F).symm
  rw [e]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.legal
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.actual_tags
