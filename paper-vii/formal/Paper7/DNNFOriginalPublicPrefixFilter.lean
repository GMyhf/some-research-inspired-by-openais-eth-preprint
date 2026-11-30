import Paper7.DNNFOriginalPublicRawTrace
import Paper7.DNNFOriginalPublicArity

/-! The original source grammar contains exactly one paired token per
tree event. All variable-name bits, clause signs and row terminators are
discarded by the parser before construction of the structural preorder. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
open OrdinarySource BitStream WordSimulation WordSimulation.MultiTape CounterCode Stmt SourceTape SourceTape.BagSource
open DefinitionalCNF

def tag : Geometry.Token→Option Bool
  | .pair b=>some (!b)
  | _=>none
def pick : Scan.Item→Option Bool
  | .token t=>tag t
  | _=>none

theorem structural (s : Shape V) : (Geometry.tree s).filterMap tag=preorder s:=by
  induction s with
  | bag b=>simp [Geometry.tree,preorder,tag]
  | attach l r hl hr=>simp [Geometry.tree,preorder,tag,hl,hr]

theorem clauses (ns : List ℕ) : (ns.flatMap Geometry.row).filterMap tag=[]:=by
  induction ns with
  | nil=>rfl
  | cons n ns ih=>simp [Geometry.row,tag,ih]

theorem from_raw (s : Shape (Fin m)) (F : CNF (Fin m)) :
    (((Raw.data s F).map Raw.tag).map Scan.Item.token).filterMap pick=preorder s:=by
  rw [Raw.actual_tags]
  have mapped (xs : List Geometry.Token) : (xs.map Scan.Item.token).filterMap pick=xs.filterMap tag:=by
    induction xs with | nil=>rfl | cons x xs ih=> simp only [List.map_cons,List.filterMap_cons,pick,ih]
  rw [mapped,Geometry.grammar,Geometry.tree_erased]
  simp [tag,structural,clauses]

def store (n w : ℕ) (out : List (Option Bool)) : Store (Option Bool) 2:=⟨![n,w],out⟩
def kernel (i : Scan.Item) : Stmt (Option Bool) 2:=
  match pick i with | none=>.skip | some b=>.seq (.emit (some b)) (.inc 0)

theorem hit (i : Scan.Item) (n w : ℕ) (out : List (Option Bool)) (b : Bool) (found : pick i=some b) :
    Does (kernel i) (store n w out) 2 (store (n+1) w (out++[some b])):=by
  rw [kernel,found]
  have change_ : update (![n,w] : Fin 2→ℕ) 0 (n+1)=![n+1,w]:=by funext j;fin_cases j <;> rfl
  have one:=Does.emit (store n w out) (some b)
  have two:=Does.inc (store n w (out++[some b])) 0
  change Does _ _ _ ⟨update (![n,w] : Fin 2→ℕ) 0 (n+1),_⟩ at two
  rw [change_] at two
  exact Does.seq one two

theorem filtered (xs : List Scan.Item) (n w : ℕ) (out : List (Option Bool)) :
    let ys:=xs.filterMap pick
    Fold.Pass kernel (store n w out) xs (2*xs.length+ys.length) (store (n+ys.length) w (out++ys.map some)):=by
  induction xs generalizing n out with
  | nil=>simpa using Fold.Pass.nil (code:=kernel) (store n w out)
  | cons x xs ih=>
    dsimp only
    cases e:pick x with
    | none=>
      have one : Does (kernel x) (store n w out) 1 (store n w out):=by rw [kernel,e];exact Does.skip _
      convert Fold.Pass.cons one (ih n out) using 1 <;> simp [e]; omega
    | some b=>
      have both:=Fold.Pass.cons (hit x n w out b e) (ih (n+1) (out++[some b]))
      convert both using 1 <;> simp [e,List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]; omega

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.PrefixFile.from_raw
