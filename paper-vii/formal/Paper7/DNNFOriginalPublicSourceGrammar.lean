import Paper7.DNNFOriginalMachineSchedule
import Paper7.DNNFOriginalPublicChildBits

/-! The input geometry is a finite alphabet. A bag-name or literal
occurrence occupies one token independent of the numeric address width;
tree branch/leaf and clause/list delimiters are the other tokens. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
open OrdinarySource DefinitionalCNF

inductive Token where
  | single (value : Bool)
  | pair (value : Bool)
  | word (literal : Bool)
  deriving DecidableEq

inductive Tag where
  | bit (value : Bool)
  | bag | literal | polarity | stop
  deriving DecidableEq

def payload (a : ℕ) (b : Bool) : List Tag :=
  List.replicate a (if b then .literal else .bag)++(if b then [.polarity] else [])

def expand (a : ℕ) : Token→List Tag
  | .single b=>[.bit b]
  | .pair b=>[.bit true,.bit b]
  | .word b=>.bit true::payload a b

def tree : Shape V→List Token
  | .bag b=>.pair true::(List.replicate b.length (.word false)++[.single false])
  | .attach l r=>.pair false::(tree l++tree r)

def row (n : ℕ) := Token.single true::(List.replicate n (.word true)++[.single false])

def grammar (s : Shape V) (sizes : List ℕ) := tree s++(.single false::(sizes.flatMap row++[.single false]))

def tag : Cell (SourcePin a)→Tag
  | .inl b=>.bit b
  | .inr (.bag ..)=>.bag
  | .inr (.literal ..)=>.literal
  | .inr (.polarity ..)=>.polarity

theorem collect (xs : List V) (p : Fin xs.length→List (Cell (SourcePin a))) (f : V→List Tag)
    (one : ∀i,(p i).map tag=f (xs.get i)) :
    (series xs.length p).map tag=xs.flatMap (fun x=>Tag.bit true::f x)++[.bit false] := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>
    have head_ : (p (0 : Fin (xs.length+1))).map tag=f x:=one ⟨0,by simp⟩
    have tail:=ih (fun j=>p j.succ) (fun j=>one j.succ)
    simp only [List.length_cons,series,List.map_cons,List.map_append,tag,List.flatMap_cons,List.cons_append,List.append_assoc,head_,tail] 

theorem constant_body (xs : List V) (p : Fin xs.length→List (Cell (SourcePin a))) (body : List Tag)
    (one : ∀i,(p i).map tag=body) :
    (series xs.length p).map tag=(List.replicate xs.length (Tag.bit true::body)).flatten++[.bit false] := by
  rw [collect xs p (fun _=>body) one]
  clear one p
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [List.flatMap_cons,List.length_cons,List.replicate_succ,List.flatten_cons,List.append_assoc,ih]

theorem word_tags (f : Fin a→SourcePin a) (t : Tag) (h : ∀j,tag (.inr (f j))=t) :
    (SourceTape.word f).map tag=List.replicate a t := by
  apply List.ext_getElem
  · simp [SourceTape.word]
  · intro j hj hk;simp only [SourceTape.word,List.getElem_map,List.getElem_ofFn,List.getElem_replicate];exact h _

theorem repeated (n : ℕ) (x : Token) (a : ℕ) :
    (List.replicate n x).flatMap (expand a)=(List.replicate n (expand a x)).flatten := by
  induction n with | zero=>rfl | succ n ih=>simp [List.replicate_succ,ih]

theorem tree_tags (s : Shape V) (f : List Bool→ℕ→Fin a→SourcePin a) (bags : ∀p n j,tag (.inr (f p n j))=.bag) :
    (nodes a s f).map tag=(tree s).flatMap (expand a) := by
  induction s generalizing f with
  | bag b=>
    have h:=constant_body b (fun i=>SourceTape.word (f [] i.val)) (payload a false)
      (fun i=>by simpa [payload] using word_tags (f [] i.val) .bag (bags [] i.val))
    simp only [nodes,List.map_cons,tag,tree,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,repeated,h,expand]
    rfl
  | attach l r hl hr=>
    have l_:=hl (fun p=>f (false::p)) (fun p=>bags (false::p))
    have r_:=hr (fun p=>f (true::p)) (fun p=>bags (true::p))
    simp [nodes,tree,expand,tag,l_,r_]

theorem row_tags (xs : Clause V) (r a : ℕ) :
    (series xs.length (fun i=>SourceTape.word (SourcePin.literal (a := a) r i.val)++[.inr (.polarity r i.val)])).map tag=
      (List.replicate xs.length (expand a (.word true))).flatten++[.bit false] := by
  apply constant_body xs _ (payload a true)
  intro j
  simp only [List.map_append,List.map_cons,List.map_nil,tag,payload,if_true]
  rw [word_tags _ .literal (fun _=>rfl)]

theorem formula_tags (F : CNF V) (a : ℕ) :
    (formulaCells a F).map tag=(F.map List.length).flatMap (fun n=>(row n).flatMap (expand a))++[.bit false] := by
  have e:=collect F (fun r=>series (F.get r).length (fun i=>SourceTape.word (SourcePin.literal (a := a) r.val i.val)++[.inr (.polarity r.val i.val)]))
    (fun xs=>(List.replicate xs.length (expand a (.word true))).flatten++[.bit false]) (fun r=>row_tags (F.get r) r.val a)
  simpa only [formulaCells,List.flatMap_map,row,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,repeated,expand,List.cons_append,List.nil_append,Function.comp_apply] using e

theorem tree_erased (s : Shape V) : tree (erased s)=tree s := by
  induction s with | bag b=>simp [tree,erased,renameShape] | attach l r hl hr=>exact congrArg (fun z=>Token.pair false::z) (congrArg₂ List.append hl hr)

theorem actual (s : Shape V) (F : CNF V) (a : ℕ) :
    (grammar (erased s) (F.map List.length)).flatMap (expand a)=(cells s F a).map tag := by
  rw [cells,List.map_append,tree_tags _ _ (fun _ _ _=>rfl)]
  simp only [grammar,tree_erased,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.flatMap_assoc,expand,List.cons_append,List.nil_append,List.map_cons,tag,formula_tags]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.Geometry.actual
