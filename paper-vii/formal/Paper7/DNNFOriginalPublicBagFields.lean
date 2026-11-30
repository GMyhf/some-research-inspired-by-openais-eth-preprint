import Paper7.DNNFOriginalPublicNamedCell
import Paper7.DNNFOriginalPublicBagSort

/-! A complete bag, addressed within the one original input file by its
grammar path. Every digit position is computed from the lengths of
preceding subtrees and the uniform word stride. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
open OrdinarySource DefinitionalCNF BitStream WordSimulation WordSimulation.MultiTape OrdinaryFile.Writer

def bagAt : Shape V→List Bool→Option (List V)
  | .bag xs,[]=>some xs | .attach l _,false::rest=>bagAt l rest | .attach _ r,true::rest=>bagAt r rest | _,_=>none

def extent (a : ℕ) : Shape V→ℕ
  | .bag xs=>3+xs.length*(a+1)
  | .attach l r=>2+extent a l+extent a r

def start (a : ℕ) : Shape V→List Bool→ℕ
  | .attach l _,false::rest=>2+start a l rest
  | .attach l r,true::rest=>2+extent a l+start a r rest
  | _,_=>3

theorem series_len (q : ℕ) (f : Fin q→Fin a→P) :
    (series q (fun i=>SourceTape.word (f i))).length=1+q*(a+1):=by
  induction q with
  | zero=>simp [series]
  | succ q ih=>
    have lens : (SourceTape.word (f 0)).length=a:=by simp [SourceTape.word]
    simp only [series,List.length_cons,List.length_append,lens,ih,Nat.succ_mul];omega

theorem extent_eq (s : Shape V) (f : List Bool→ℕ→Fin a→P) : (nodes a s f).length=extent a s:=by
  induction s generalizing f with
  | bag b=>simp [nodes,extent,series_len];omega
  | attach l r l_ r_=>simp [nodes,extent,l_,r_];omega

theorem located (s : Shape V) (path : List Bool) (b : List V) (exists_ : bagAt s path=some b) (f : List Bool→ℕ→Fin a→P) :
    ∃pre post,nodes a s f=pre++series b.length (fun i=>SourceTape.word (f path i.val))++post ∧ pre.length+1=start a s path := by
  induction s generalizing f path with
  | bag xs=>
    cases path with
    | nil=>
      have same : xs=b:=Option.some.inj exists_
      subst xs
      exact ⟨[.inl true,.inl true],[],by simp [nodes],rfl⟩
    | cons v rest=>simp [bagAt] at exists_
  | attach l r lh rh=>
    cases path with
    | nil=>simp [bagAt] at exists_
    | cons d path=>
      cases d with
      | false=>
        obtain ⟨pre,post,eq,len⟩:=lh path exists_ (fun p=>f (false::p))
        exact ⟨.inl true::.inl false::pre,post++nodes a r (fun p=>f (true::p)),by simp [nodes,eq,List.append_assoc],by simp [start];omega⟩
      | true=>
        obtain ⟨pre,post,eq,len⟩:=rh path exists_ (fun p=>f (true::p))
        exact ⟨.inl true::.inl false::(nodes a l (fun p=>f (false::p))++pre),post,
          by simp [nodes,eq,List.append_assoc],by simp [start,extent_eq];omega⟩

theorem indexed (q : ℕ) (f : Fin q→Fin a→P) (i : Fin q) :
    ∃pre post,series q (fun j=>SourceTape.word (f j))=pre++SourceTape.word (f i)++post ∧ pre.length=1+i.val*(a+1) := by
  induction q with
  | zero=>exact i.elim0
  | succ q ih=>
    refine Fin.cases ?_ (fun j=>?_) i
    · exact ⟨[.inl true],series q (fun j=>SourceTape.word (f j.succ)),rfl,by simp⟩
    · obtain ⟨pre,post,eq,len⟩:=ih (fun i=>f i.succ) j
      exact ⟨.inl true::(SourceTape.word (f 0)++pre),post,by simp [series,eq,List.append_assoc],
        by simp [SourceTape.word,len,Nat.succ_mul];omega⟩

theorem name_at (s : Shape V) (path : List Bool) (b : List V) (hit : bagAt s path=some b) (i : Fin b.length) :
    nameAt s path i.val=some (b.get i) := by
  induction s generalizing path with
  | bag xs=>
    cases path with
    | nil=>have e : xs=b:=Option.some.inj hit;subst xs;exact List.getElem?_eq_getElem i.isLt
    | cons d l=>simp [bagAt] at hit
  | attach l r hl hr=>
    cases path with
    | nil=>simp [bagAt] at hit
    | cons d tail=>cases d with | false=>exact hl tail hit | true=>exact hr tail hit

theorem original {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (path : List Bool) (b : List (Fin m)) (hit : bagAt s path=some b) :
    let a:=addressWidth m
    let src:=(sourceCodec (address m)).bits (s,F)
    let x:=start a s path
    BagScan.location x a b.length≤src.length ∧ BagScan.raw (input src) x a b.length=rawPins (Equiv.refl _) b.get := by
  let a:=addressWidth m
  let x:=start a s path
  let f:=fun i : Fin b.length=>SourcePin.bag (a:=a) path i.val
  obtain ⟨pre,post,placed,length_⟩:=located s path b hit (SourcePin.bag (a:=a))
  let suffix_:=post++(.inl false::formulaCells a F)
  have file : cells s F a=pre++series b.length (fun i=>SourceTape.word (f i))++suffix_:=by simp [cells,placed,f,suffix_,List.append_assoc]
  rw [←actual_file]
  dsimp only
  constructor
  · change BagScan.location (start a s path) a b.length≤(view (sourcePins s F) (cells s F a)).length
    simp only [file,view,List.length_map,List.length_append,series_len,BagScan.location]
    omega
  · funext z
    rcases z with ⟨i,j⟩
    obtain ⟨before,after,inside,len⟩:=indexed b.length f i
    have source : cells s F a=(pre++before)++SourceTape.word (f i)++(after++suffix_):=by rw [file,inside];simp only [List.append_assoc]
    have actual:=word_at (sourcePins s F) (f i) (pre++before) (after++suffix_) j
    have pos : (pre++before).length=BagScan.location x a i.val:=by simp only [List.length_append,len,BagScan.location,x];omega
    rw [←source,pos] at actual
    have live:=name_at s path b hit i
    have correct : sourcePins s F (f i j)=rawPins (Equiv.refl _) b.get (i,j):=by simp [f,sourcePins,live,rawPins,addressBits]
    exact actual.trans correct

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.original
