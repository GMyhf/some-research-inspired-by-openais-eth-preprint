import Paper7.DNNFOriginalPublicOriginPositions

/-! Four tags, the two original bag banks, and the intermediate slot
are determined at a compressed normalized row from real postorder
operands. Missing parents and unused operands have all-zero bits. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
open OrdinarySource

inductive Kind | leaf | edge | lift | join deriving DecidableEq
inductive Pin | tag (k : Kind) | child | parent | slot deriving DecidableEq

def select (pin : Pin) (k : Kind) (constant : Bool→α) (lo hi st : α) : α :=
  match pin with | .tag j=>constant (decide (k=j)) | .child=>lo | .parent=>hi | .slot=>st

def digit (pin : Pin) (j : ℕ) : Row w→Bool
  | .leaf n=>select pin .leaf id (decide (n=j)) false false
  | .edge c p h=>select pin .edge id (decide (c=j)) (decide (p=some j)) (decide (h.val=j))
  | .lift p=>select pin .lift id false (decide (p=some j)) false
  | .join p=>select pin .join id false (decide (p=j)) false

def read (pin : Pin) (j : ℕ) (r : Option (Row w)):=r.elim false (digit pin j)

def leafBit (pin : Pin) (offset : ℕ) (fresh : Bool) :=
  if offset=0 then select pin .leaf id fresh false false else false

def nearBit (pin : Pin) (w offset j : ℕ) (interior child parent : Bool) :=
  if offset<w then select pin .edge id child parent (decide (offset=j))
  else if offset=w then select pin .lift id false parent false
  else if interior && decide (offset=w+1) then select pin .join id false parent false else false

theorem bridge_size (w c : ℕ) (p : Option ℕ) : (bridge w c p).length=w+1:=by simp [bridge,stages_size]

theorem joined_at (w c p i : ℕ) :
    (bridge w c (some p)++[Row.join p])[i]?=
      if h:i<w then some (.edge c (some p) ⟨i,h⟩) else if i=w then some (.lift (some p))
      else if i=w+1 then some (.join p) else none:=by
  by_cases early:i<w+1
  · have within:i<(bridge w c (some p)).length:=by rw [bridge_size];exact early
    rw [List.getElem?_append_left within,bridge_at,if_neg (Nat.ne_of_lt early)]
  · have past:(bridge w c (some p)).length ≤ i :=by rw [bridge_size];omega
    rw [List.getElem?_append_right past,bridge_size,dif_neg (by omega),if_neg (by omega)]
    by_cases last_:i=w+1
    · subst i;simp
    · rw [if_neg last_,List.getElem?_eq_none (by simp;omega)]

theorem leaf_read (s : State) (pin : Pin) (j i w : ℕ) :
    read pin j ((step w false s).1[i]?)=leafBit pin i (lane s 0 j):=by
  obtain ⟨n,ss⟩:=s
  cases i <;> rfl

theorem join_read (s : State) (pin : Pin) (j i w : ℕ) (legal : 2≤s.stack.length) :
    read pin j ((step w true s).1[i]?)=nearBit pin w i j true (lane s 1 j) (lane s 2 j):=by
  obtain ⟨n,ss⟩:=s
  cases ss with
  | nil=>simp at legal
  | cons c ss=>
    cases ss with
    | nil=>simp at legal
    | cons p ss=>
      change read pin j ((bridge w c (some p)++[Row.join p])[i]?)=_
      rw [joined_at]
      by_cases eh:i<w
      · simp [eh,nearBit,read,digit,lane]
      · by_cases pass:i=w
        · simp [pass,nearBit,read,digit,lane]
        · by_cases last_:i=w+1 <;> simp [eh,pass,last_,nearBit,read,digit,lane]

theorem root_read (w i j : ℕ) (pin : Pin) :
    read pin j ((bridge w 0 none)[i]?)=nearBit pin w i j false (decide (0=j)) false:=by
  rw [bridge_at]
  by_cases eh:i<w <;> by_cases pass:i=w <;> simp [eh,pass,nearBit,read,digit]

theorem at_legal (xs : List Bool) (s : State) (legal_ : legal xs s) (t : ℕ) (ht:t<xs.length) (b:source xs t=true):
    2≤(prior xs s t).stack.length:=by
  induction xs generalizing s t with
  | nil=>simp at ht
  | cons c xs ih=>
    cases t with
    | zero=>exact legal_.1 b
    | succ t=>exact ih (advance s c) legal_.2 t (by simpa using ht) b

def signal (xs : List Bool) (w t offset : ℕ) (pin : Pin) (j : ℕ) :=
  let s:=history (source xs) t
  if t=xs.length then nearBit pin w offset j false (decide (0=j)) false
  else if source xs t then nearBit pin w offset j true (lane s 1 j) (lane s 2 j)
  else leafBit pin offset (lane s 0 j)

theorem event (s : Shape V) (w t offset : ℕ) (pin : Pin) (j : ℕ) (ht:t<(postorder s).length) :
    signal (postorder s) w t offset pin j=read pin j
      ((step w (source (postorder s) t) (history (source (postorder s)) t)).1[offset]?):=by
  let xs:=postorder s
  unfold signal
  rw [if_neg (Nat.ne_of_lt ht)]
  cases hit:source (postorder s) t with
  | false=>exact (leaf_read ..).symm
  | true=>
    apply Eq.symm;apply join_read
    have good:=at_legal xs ⟨0,[]⟩ (legal_tree s 0 []) t ht hit
    exact (at_prefix xs t ht.le).symm ▸ good

end Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.PublicTree.Origins.Operand.event
