import Paper7.DNNFOriginalPublicPortFile
import Paper7.DNNFOriginalPublicComparatorMachine

/-! Bag and clause-literal digits form contiguous physical words in the
original source file. These facts are proved by descending its actual
grammar, including branch tokens and list delimiters. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

theorem series_piece (n : ℕ) (f : Fin n→List (Cell P)) (i : Fin n) :
    ∃pre post,series n f=pre++f i++post := by
  induction n with
  | zero=>exact i.elim0
  | succ n ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨[.inl true],series n (fun h=>f h.succ),rfl⟩
    · obtain ⟨pre,post,eq⟩:=ih (fun h=>f h.succ) j
      exact ⟨.inl true::(f 0++pre),post,by simp [series,eq,List.append_assoc]⟩

theorem tree_piece (s : Shape V) (f : List Bool→ℕ→Fin a→P) (path : List Bool) (i : ℕ) (v : V) (hit : nameAt s path i=some v) :
    ∃pre post,nodes a s f=pre++word (f path i)++post := by
  induction s generalizing f path with
  | bag b=>
    cases path with
    | cons h tail=>cases h <;> simp [nameAt] at hit
    | nil=>
      have hi : i<b.length:=by by_contra! bad;simp [nameAt,List.getElem?_eq_none bad] at hit
      obtain ⟨p,q,eq⟩:=series_piece b.length (fun j=>word (f [] j.val)) ⟨i,hi⟩
      exact ⟨.inl true::.inl true::p,q,by simp [nodes,eq]⟩
  | attach l r li ri=>
    cases path with
    | nil=>simp [nameAt] at hit
    | cons h rest=>
      cases h with
      | false=>
        obtain ⟨p,q,eq⟩:=li (fun p=>f (false::p)) rest hit
        exact ⟨.inl true::.inl false::p,q++nodes a r (fun p=>f (true::p)),by simp [nodes,eq,List.append_assoc]⟩
      | true=>
        obtain ⟨p,q,eq⟩:=ri (fun p=>f (true::p)) rest hit
        exact ⟨.inl true::.inl false::(nodes a l (fun p=>f (false::p))++p),q,by simp [nodes,eq,List.append_assoc]⟩

inductive NameField (s : Shape V) (F : CNF V) where
  | bag (path : List Bool) (i : ℕ) (v : V) (hit : nameAt s path i=some v)
  | literal (r : Fin F.length) (i : Fin (F.get r).length)

def NameField.pins (f : NameField s F) (a : ℕ) : Fin a→SourcePin a :=
  match f with | .bag p j _ _=>SourcePin.bag p j | .literal r i=>SourcePin.literal r.val i.val

theorem NameField.piece (h : NameField s F) (a : ℕ) :
    ∃pre post,cells s F a=pre++word (h.pins a)++post := by
  cases h with
  | bag p i v live=>
    obtain ⟨x,y,e⟩:=tree_piece s SourcePin.bag p i v live
    exact ⟨x,y++(.inl false::formulaCells a F),by simp [cells,e,NameField.pins,List.append_assoc]⟩
  | literal r i=>
    let words_:=fun (k j : ℕ)=>word (SourcePin.literal (a := a) k j)++[.inr (.polarity k j)]
    let line:=fun k : Fin F.length=>series (F.get k).length (fun j=>words_ k.val j.val)
    obtain ⟨p,q,form⟩:=series_piece F.length line r
    obtain ⟨u,z,cl⟩:=series_piece (F.get r).length (fun j=>words_ r.val j.val) i
    change formulaCells a F=p++line r++q at form
    change line r=u++words_ r.val i.val++z at cl
    rw [cl] at form
    exact ⟨nodes a s SourcePin.bag++(.inl false::(p++u)),(.inr (.polarity r.val i.val)::(z++q)),by
      simp [cells,form,words_,NameField.pins,List.append_assoc]⟩

theorem word_at (v : P→Bool) (p : Fin a→P) (pre post : List (Cell P)) (j : Fin a) :
    input (view v (pre++word p++post)) (pre.length+j.val:ℕ)=v (p j) := by
  let sx:=view v (pre++word p++post)
  have lo : pre.length+j.val<sx.length:=by simp [sx,view,word];omega
  have read_:=Flat.external_at sx.get ⟨pre.length+j.val,lo⟩
  change input sx (pre.length+j.val:ℕ)=sx[pre.length+j.val] at read_
  rw [read_]
  simp only [sx,view,List.map_append,List.append_assoc]
  rw [List.getElem_append_right (by simp)]
  simp only [List.length_map,Nat.add_sub_cancel_left]
  rw [List.getElem_append_left (by simp [word])]
  simp [word]

theorem NameField.interval {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (h : NameField s F) :
    let a:=addressWidth m
    let source:=(sourceCodec (address m)).bits (s,F)
    ∃b,b+a≤source.length ∧ ∀j : Fin a,input source (b+j.val:ℕ)=sourcePins s F (h.pins a j) := by
  obtain ⟨pre,post,eq⟩:=h.piece (addressWidth m)
  rw [←actual_file]
  dsimp only
  rw [eq]
  refine ⟨pre.length,?_,fun j=>word_at _ _ _ _ j⟩
  simp [view,word]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.NameField.interval
