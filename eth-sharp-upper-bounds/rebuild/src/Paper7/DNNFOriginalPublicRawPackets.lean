import Paper7.DNNFOriginalPublicForestPrice

/-! Group the actual serialized source bits into their grammar packets.
A packet carries real name digits and the real literal sign. Erasing
those data gives the independently specified bare geometry file. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open OrdinarySource DefinitionalCNF BitStream WordSimulation OrdinaryFile.Writer

inductive Packet (a : ℕ) where
  | single (bit : Bool)
  | pair (kind : Bool)
  | name (digits : Fin a→Bool)
  | literal (digits : Fin a→Bool) (polarity : Bool)

def original : Packet a→List Bool
  | .single b=>[b] | .pair b=>[true,b] | .name f=>true::List.ofFn f | .literal f s=>true::(List.ofFn f++[s])

def tag : Packet a→Geometry.Token
  | .single b=>.single b | .pair b=>.pair b | .name _=>.word false | .literal _ _=>.word true

def tree (s : Shape V) (f : List Bool→ℕ→Fin a→Bool) : List (Packet a):=
  match s with
  | .bag b=>.pair true::(List.ofFn (fun i : Fin b.length=>Packet.name (f [] i.val))++[.single false])
  | .attach l r=>.pair false::(tree l (fun p=>f (false::p))++tree r (fun p=>f (true::p)))

def row {V : Type} {F : CNF V} (r : Fin F.length) (f : ℕ→ℕ→Fin a→Bool) (sign_ : ℕ→ℕ→Bool) : List (Packet a):=
  .single true::(List.ofFn (fun j : Fin ((F : CNF V).get r).length=>Packet.literal (f r j) (sign_ r j))++[.single false])

def formula (F : CNF V) (f : ℕ→ℕ→Fin a→Bool) (sign_ : ℕ→ℕ→Bool) : List (Packet a):=
  (List.ofFn (fun i=>row (F:=F) i f sign_)).flatten++[.single false]

def data {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) : List (Packet (addressWidth m)):=
  let v:=sourcePins s F
  tree s (fun p n i=>v (.bag p n i))++(.single false::formula F (fun r j i=>v (.literal r j i)) (fun r j=>v (.polarity r j)))

theorem names (q : ℕ) (f : Fin q→Packet a) (cells : Fin q→List (Cell P)) (v : P→Bool)
    (encoded : ∀i,original (f i)=true::view v (cells i)) :
    (List.ofFn f).flatMap original++[false]=view v (series q cells) := by
  induction q with
  | zero=>rfl
  | succ q ih=>
    rw [List.ofFn_succ,List.flatMap_cons,encoded]
    simp only [series,view,List.map_cons,List.map_append,Sum.elim_inl,id_eq,List.cons_append,List.append_assoc]
    exact congrArg (fun t=>true::(view v (cells 0)++t)) (ih (fun j=>f j.succ) (fun j=>cells j.succ) (fun j=>encoded j.succ))

theorem digits (v : P→Bool) (f : Fin a→P) : List.ofFn (fun j=>v (f j))=view v (SourceTape.word f):=by
  apply List.ext_getElem
  · simp [view,SourceTape.word]
  · intro j h₁ h₂;simp [view,SourceTape.word]

theorem tree_file (s : Shape V) (f : List Bool→ℕ→Fin a→P) (v : P→Bool) :
    (tree s (fun p n j=>v (f p n j))).flatMap original=view v (nodes a s f) := by
  induction s generalizing f with
  | bag xs=>
    have equal:=names xs.length (fun i=>Packet.name (fun j=>v (f [] i.val j))) (fun i=>SourceTape.word (f [] i.val)) v
      (fun i=>congrArg (true::·) (digits v (f [] i.val)))
    simp only [tree,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,original,List.append_nil,List.cons_append,List.nil_append,
      nodes,view,List.map_cons,Sum.elim_inl,id_eq] at equal ⊢
    rw [equal]
  | attach l r lh rh=>
    simp only [tree,List.flatMap_cons,List.flatMap_append,original,nodes,view,List.map_cons,List.map_append,Sum.elim_inl,id_eq,List.cons_append,List.nil_append]
    rw [lh (fun p=>f (false::p)),rh (fun p=>f (true::p))];rfl

theorem row_file {F : CNF V} (r : Fin F.length) (v : SourcePin a→Bool) :
    (row r (fun n k j=>v (.literal n k j)) (fun n k=>v (.polarity n k))).flatMap original =
      true::view v (series (F.get r).length (fun i=>SourceTape.word (SourcePin.literal r.val i.val)++[.inr (.polarity r.val i.val)])) := by
  let cells:=fun i : Fin (F.get r).length=>SourceTape.word (SourcePin.literal (a:=a) r.val i.val)++[.inr (.polarity r.val i.val)]
  have eq:=names (F.get r).length (fun i=>Packet.literal (fun j=>v (.literal r.val i.val j)) (v (.polarity r.val i.val))) cells v
    (fun i=>by simp only [original,cells,view,List.map_append,List.map_cons,List.map_nil,Sum.elim_inr];rw [digits];rfl)
  simp only [row,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,original,List.append_nil,List.cons_append,List.nil_append]
  exact congrArg (true::·) eq

theorem formula_file (F : CNF V) (v : SourcePin a→Bool) :
    (formula F (fun n k j=>v (.literal n k j)) (fun n k=>v (.polarity n k))).flatMap original=view v (formulaCells a F) := by
  let c:=fun r : Fin F.length=>series (F.get r).length (fun i=>SourceTape.word (SourcePin.literal (a:=a) r.val i.val)++[.inr (.polarity r.val i.val)])
  have groups (n : ℕ) (f : Fin n→List (Packet a)) (g : Fin n→List (Cell (SourcePin a))) (rows : ∀i,(f i).flatMap original=true::view v (g i)) :
      (List.ofFn f).flatten.flatMap original++[false]=view v (series n g) := by
    induction n with
    | zero=>rfl
    | succ n ih=>
      simp only [List.ofFn_succ,List.flatten_cons,List.flatMap_append,rows,series,view,List.map_cons,List.map_append,Sum.elim_inl,id_eq,List.cons_append,List.append_assoc]
      exact congrArg (fun y=>true::(view v (g 0)++y)) (ih (fun j=>f j.succ) (fun j=>g j.succ) (fun j=>rows j.succ))
  simpa only [formula,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,original,List.append_nil] using
    groups F.length (fun i=>row (F:=F) i (fun n k j=>v (.literal n k j)) (fun n k=>v (.polarity n k))) c (fun i=>row_file i v)

theorem actual {m : ℕ} (s : Shape (Fin m)) (F : CNF (Fin m)) :
    (data s F).flatMap original=(sourceCodec (address m)).bits (s,F) := by
  rw [←actual_file]
  simp only [data,List.flatMap_append,List.flatMap_cons,tree_file,formula_file,original,cells,view,List.map_append,List.map_cons,Sum.elim_inl,id_eq,
    List.cons_append,List.nil_append]

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.actual
