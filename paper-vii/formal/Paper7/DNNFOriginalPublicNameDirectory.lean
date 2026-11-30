import Paper7.DNNFOriginalPublicNameFields

/-! For each actual name occurrence, the directory contains its complete
consecutive sequence of physical digit addresses. The same start index
reads the bit pins from the unmodified source. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource DefinitionalCNF BitStream OrdinaryFile.Writer
open Geometry Geometry.Directory

theorem append_ports (p : ℕ) (xs ys : List (Cell P)) :
    ports p (xs++ys)=ports p xs++ports (p+xs.length) ys := by
  induction xs generalizing p with
  | nil=>simp [ports]
  | cons x xs ih=>
    have e : p+1+xs.length=p+(x::xs).length:=by simp;omega
    cases x <;> simp only [List.cons_append,ports,ih,e]

theorem word_ports (n : ℕ) (f : Fin a→P) : ports n (word f)=List.ofFn (fun j=>(f j,n+j.val)) := by
  induction a generalizing n with
  | zero=>simp [word,ports]
  | succ a ih=>
    rw [word,List.ofFn_succ,List.ofFn_succ (f := fun (j : Fin (a+1))=>(f j,n+j.val))]
    change (f 0,n)::ports (n+1) (word (fun j=>f j.succ))=_
    rw [ih]
    apply congrArg (List.cons (f 0,n))
    apply congrArg List.ofFn
    funext j
    exact congrArg (Prod.mk (f j.succ)) (by change n+1+j.val=n+(j.val+1);omega)

def NameField.kind (h : NameField s F) : Tag := match h with | .bag ..=>.bag | .literal ..=>.literal

theorem NameField.tagged (h : NameField s F) (a : ℕ) (j : Fin a) : Directory.kind (h.pins a j)=h.kind:=by cases h <;> rfl

theorem NameField.located {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (h : NameField s F) :
    let a:=addressWidth m
    let xs:=(grammar (erased s) (F.map List.length)).flatMap (expand a)
    let source:=(sourceCodec (address m)).bits (s,F)
    ∃b, b+a≤source.length ∧ (∀j : Fin a,input source (b+j.val:ℕ)=sourcePins s F (h.pins a j)) ∧
      ∃pre post,collection xs=(pre++(List.ofFn (fun j : Fin a=>(h.kind,b+j.val)))++post).flatMap record := by
  let a:=addressWidth m
  let xs:=(grammar (erased s) (F.map List.length)).flatMap (expand a)
  let src:=cells s F a
  obtain ⟨pre,post,contains⟩:=h.piece a
  have emitted : entries 0 xs=(ports 0 src).map (Prod.map Directory.kind id):=(Directory.original s F a).1
  have len : xs.length=src.length:=by change ((grammar (erased s) (F.map List.length)).flatMap (expand a)).length=_;rw [actual,List.length_map]
  let begin_:=pre.length
  let tail:=begin_+a
  have split : ports 0 src=ports 0 pre++List.ofFn (fun j=>(h.pins a j,begin_+j.val))++ports tail post:=by
    change ports 0 (cells s F a)=_
    rw [contains,append_ports,append_ports,word_ports]
    simp [word,begin_,tail,List.append_assoc]
  have ids : (List.ofFn (fun j=>(h.pins a j,begin_+j.val))).map (Prod.map Directory.kind id)=List.ofFn (fun j : Fin a=>(h.kind,begin_+j.val)) := by
    simp [List.map_ofFn,Function.comp_def,h.tagged]
  dsimp only
  refine ⟨begin_,?_,?_,(ports 0 pre).map (Prod.map Directory.kind id),((ports tail post).map (Prod.map Directory.kind id))++[(.stop,src.length)],?_⟩
  · rw [←actual_file,contains];simp [begin_,view,word,a]
  · intro j;rw [←actual_file,contains];exact word_at _ _ _ _ j
  · change collection xs=_
    rw [collection,emitted,split,List.map_append,List.map_append,ids,len]
    simp only [List.append_assoc]
    rfl

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.NameField.located
