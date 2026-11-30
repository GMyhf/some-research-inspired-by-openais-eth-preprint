import Paper7.DNNFOriginalSourcePhysical
import Paper7.WordMultiTapeFlatExecution

/-! Every physical source name/sign wire can be located in the original
serialized file using only its grammar and list lengths. Marker cells stay
in place, so the machine's initial data need no rearrangement. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile.Writer BitStream WordSimulation DefinitionalCNF

deriving instance DecidableEq for SourcePin

abbrev Cell (P : Type) := Bool ⊕ P
def view (v : P→Bool) (ls : List (Cell P)) := ls.map (Sum.elim id v)

def series : (n : ℕ)→(Fin n→List (Cell P))→List (Cell P)
  | 0,_=>[.inl false]
  | n+1,f=>.inl true::(f 0++series n (fun i=>f i.succ))

theorem series_has (n : ℕ) (f : Fin n→List (Cell P)) (p : P) :
    Sum.inr p∈series n f ↔ ∃i,Sum.inr p∈f i := by
  induction n with
  | zero=>simp [series]
  | succ n ih=>
    simp only [series,List.mem_cons,Sum.inr_ne_inl,false_or,List.mem_append,ih]
    exact ⟨fun h=>h.elim (fun first=>⟨0,first⟩) (fun ⟨i,hi⟩=>⟨i.succ,hi⟩),
      fun ⟨i,hi⟩=>Fin.cases (fun h=>Or.inl h) (fun j h=>Or.inr ⟨j,h⟩) i hi⟩

theorem series_view (c : Codec X) (xs : List X) (v : P→Bool) (f : Fin xs.length→List (Cell P))
    (each : ∀i tail,view v (f i)++tail=c.put (xs.get i) tail) (tail : Tape) :
    view v (series xs.length f)++tail=putList c xs tail := by
  induction xs generalizing tail with
  | nil=>rfl
  | cons x xs ih=>
    simp only [List.length_cons,series,view,List.map_cons,List.map_append,Sum.elim_inl,id_eq,List.cons_append,List.append_assoc]
    change true::(view v (f ⟨0,by simp⟩)++(view v (series xs.length (fun j=>f j.succ))++tail))=_
    rw [ih (fun j=>f j.succ) (fun j=>each j.succ),each]
    rfl

def word (f : Fin a→P) : List (Cell P) := List.ofFn (fun j=>Sum.inr (f j))

theorem word_view {m : ℕ} (x : Fin m) (f : Fin (addressWidth m)→P) (v : P→Bool)
    (h : ∀j,v (f j)=addressBits x j) (tail : Tape) :
    view v (word f)++tail=(address m).put x tail := by
  have eq : view v (word f)=digits (addressWidth m) x.val := by
    apply List.ext_getElem
    · simp [view,word,digits]
    · intro j hj hk
      simpa [view,word,digits] using h ⟨j,by simpa [digits] using hk⟩
  rw [eq]
  exact digits_low _ _ _

def nodes (a : ℕ) : (s : Shape V)→(List Bool→ℕ→Fin a→P)→List (Cell P)
  | .bag b,f=>.inl true::.inl true::series b.length (fun i=>word (f [] i.val))
  | .attach l r,f=>.inl true::.inl false::(nodes a l (fun path=>f (false::path))++nodes a r (fun path=>f (true::path)))

theorem nodes_view {m : ℕ} (s : Shape (Fin m)) (f : List Bool→ℕ→Fin (addressWidth m)→P) (v : P→Bool)
    (ok : ∀path i x,nameAt s path i=some x→∀j,v (f path i j)=addressBits x j)
    (more : List (Shape.Token (Fin m))) (tail : Tape) :
    view v (nodes _ s f)++putList (Shape.tokenCodec (address m)) more tail =
      putList (Shape.tokenCodec (address m)) (s.tokens++more) tail := by
  induction s generalizing f more with
  | bag b=>
    change true::true::(view v (series b.length _)++_)=true::true::putList _ b _
    exact congrArg (fun z=>true::true::z) (series_view (address m) b v _ (fun i rest=>
      word_view (b.get i) _ v (ok [] i.val _ (List.getElem?_eq_getElem i.isLt)) rest) _)
  | attach l r hl hr=>
    simp only [nodes,view,List.map_cons,List.map_append,Sum.elim_inl,id_eq,List.cons_append,List.append_assoc,
      Shape.tokens]
    change true::false::(view v (nodes _ l _)++(view v (nodes _ r _)++putList (Shape.tokenCodec (address m)) more tail))=_
    rw [hr _ (fun path=>ok (true::path)),hl _ (fun path=>ok (false::path))]
    rfl

def formulaCells (a : ℕ) (F : CNF V) : List (Cell (SourcePin a)) :=
  series F.length (fun r=>series (F.get r).length (fun i=>
    word (SourcePin.literal r.val i.val)++[.inr (.polarity r.val i.val)]))

def cells (s : Shape V) (F : CNF V) (a : ℕ) : List (Cell (SourcePin a)) :=
  nodes a s SourcePin.bag++(.inl false::formulaCells a F)

theorem formula_view {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) (tail : Tape) :
    view (sourcePins s F) (formulaCells _ F)++tail=(formula (address m)).put F tail := by
  apply series_view
  intro r rest
  apply series_view
  intro i rest
  have active : F[r.val]?.bind (fun xs=>xs[i.val]?)=some ((F.get r).get i) := by simp
  change view _ (word _++_)++_=(address m).put _ (_::_)
  simp only [view,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.cons_append,List.nil_append,Sum.elim_inr]
  change view _ (word _)++(sourcePins s F (.polarity r.val i.val)::rest)=_
  have sign : sourcePins s F (.polarity r.val i.val)=((F.get r).get i).2 := by simp [sourcePins]
  rw [sign]
  apply word_view
  intro j
  simp only [sourcePins,active,Option.elim_some]

theorem actual_file {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) :
    view (sourcePins s F) (cells s F (addressWidth m)) = (sourceCodec (address m)).bits (s,F) := by
  let v:=sourcePins s F
  have h:=nodes_view s SourcePin.bag v (fun path i x hit j=>by simp [v,sourcePins,hit]) [] ((formula (address m)).put F [])
  rw [List.append_nil] at h
  have Fbits:=formula_view s F []
  rw [List.append_nil] at Fbits
  change view v (nodes _ s SourcePin.bag++(.inl false::formulaCells _ F))=_
  simpa only [view,List.map_append,List.map_cons,Sum.elim_inl,id_eq] using
    (show view v (nodes _ s SourcePin.bag)++(false::view v (formulaCells _ F))=_ from by rw [Fbits];exact h)

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.actual_file
