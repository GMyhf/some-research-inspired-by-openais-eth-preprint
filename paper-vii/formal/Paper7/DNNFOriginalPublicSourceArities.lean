import Paper7.DNNFOriginalPublicOriginalRecords
import Paper7.DNNFOriginalPublicAbsoluteTime

/-! The record-plan leaf and join flags physically produced from the
original file are exactly the arity letters driving the child stack.
The number of rows uses only the original measured bag count and width. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
open OrdinarySource BitRows WordSimulation BitStream DefinitionalCNF WordSimulation.MultiTape CounterCode.Stmt.Emitter
open SourceTape SourceTape.BagSource Origins OrdinaryFile.Writer

def arityOf : Origins.Row w→Arity | .leaf _=>.atom | .edge .. | .lift _=>.unary | .join _=>.binary

theorem slot_arities (c : ℕ) (p : Option ℕ) (n : ℕ) (h:n≤w):
    (stages c p n h).map arityOf=List.replicate n .unary:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [stages,List.map_append,ih (by omega),List.map_cons,List.map_nil,arityOf,List.replicate_succ']

theorem bridge_arities (w c : ℕ) (p : Option ℕ):(bridge w c p).map arityOf=padding w:=by
  simp only [bridge,List.map_append,slot_arities,List.map_cons,List.map_nil,arityOf,padding,List.replicate_succ']

theorem tree_arities (s : Shape V) (o w : ℕ):
    (Origins.interior w s o).map arityOf=(postorder s).flatMap (fragment w):=by
  induction s generalizing o with
  | bag=>rfl
  | attach l r hl hr=>simp [Origins.interior,postorder,hl,hr,bridge_arities,fragment,arityOf,List.append_assoc]

theorem file_arities (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    (generate w (postorder s)).map arityOf=encoded (plan s F w).layout:=by
  rw [Origins.generated,List.map_append,tree_arities,bridge_arities]
  exact (normalized_geometry s _).symm

def nodeCount (B W : Term d):=((B.times (W.plus (.constant 3))).minus (.constant 1))

theorem bags_are_leaves (s : Shape V):leaves s=(paths s).length:=by
  induction s with
  | bag=>rfl
  | attach l r il ir=>simp only [leaves,paths,List.length_append,List.length_map,il,ir]

theorem true_count (s : Shape (Fin m)) (F : CNF (Fin m)) (w : ℕ):
    (plan s F w).layout.count=(paths s).length*(w+3)-1:=by
  let data:=fun j=>reference s F w (ordinal s 0 j)
  change (bridgePlan _ _ (fromSites s data)).layout.count=_
  rw [bridge_count]
  have q:=sites_count s data
  rw [bags_are_leaves s] at q;omega

theorem source_arity (s : Shape (Fin m)) (F : CNF (Fin m)) (w i : ℕ) (hi:i<(plan s F w).layout.count):
    let a:=Absolute.read (encoded (plan s F w).layout) i
    actualFlag s w i .leaf=decide (a=.atom) ∧ actualFlag s w i .join=decide (a=.binary):=by
  let ls:=generate w (postorder s)
  have ar:=file_arities s F w
  have card:ls.length=(plan s F w).layout.count:=
    (List.length_map (f:=arityOf) (as:=ls)).symm.trans ((congrArg List.length ar).trans (encoded_length _))
  let r:=ls[i]'(hi.trans_eq card.symm)
  have hit:ls[i]?=some r:=List.getElem?_eq_getElem (hi.trans_eq card.symm)
  have code:(encoded (plan s F w).layout)[i]?=some (arityOf r):=by
    rw [←ar,List.getElem?_map,show (generate w (postorder s))[i]?=some r from hit]
    rfl
  simp only [Absolute.read,code,Option.getD_some,actualFlag,show (generate w (postorder s))[i]?=some r from hit]
  cases r <;> exact ⟨rfl,rfl⟩

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.RawTableau.source_arity
