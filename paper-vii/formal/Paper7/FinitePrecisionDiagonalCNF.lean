import Paper7.AlgebraCountCNF

/-! The printed width-two count gadget with independent left and right
pins. Extra bits may attach independently to either end of each equality. -/

namespace Paper7.DiagonalCNF
open DefinitionalCNF
open scoped BigOperators
variable {m:ℕ}

abbrev Aux (a b:Fin m→ℕ) (i:Fin m):=Fin (a i)⊕Fin (b i)
abbrev Slot (a b:Fin m→ℕ) (i:Fin m):=Bool⊕Aux a b i
abbrev Var (a b:Fin m→ℕ):=(i:Fin m)×Slot a b i
abbrev State (a b:Fin m→ℕ):=(i:Fin m)→Unit⊕(Aux a b i→Bool)

def left (a b:Fin m→ℕ) (i:Fin m) : Var a b:=⟨i,.inl false⟩
def right (a b:Fin m→ℕ) (i:Fin m) : Var a b:=⟨i,.inl true⟩
def aux (a b:Fin m→ℕ) (i:Fin m) (k:Aux a b i) : Var a b:=⟨i,.inr k⟩

def equality (a b:Fin m→ℕ) (i:Fin m) : CNF (Var a b):=
  [[(left a b i,false),(right a b i,true)],[(left a b i,true),(right a b i,false)]]

def guards {V:Type} (w:V) (n:ℕ) (f:Fin n→V) : CNF V:=
  (List.finRange n).map (fun j=>[(w,true),(f j,false)])

def block (a b:Fin m→ℕ) (i:Fin m) : CNF (Var a b):=
  equality a b i++guards (left a b i) (a i) (fun j=>aux a b i (.inl j))++
    guards (right a b i) (b i) (fun j=>aux a b i (.inr j))

def formula (a b:Fin m→ℕ) : CNF (Var a b):=(List.finRange m).flatMap (block a b)

def pinned (a b:Fin m→ℕ) (x y:Fin m→Bool) : CNF (Var a b):=
  formula a b++CountCNF.pinCNF (List.finRange m) (left a b) x++
    CountCNF.pinCNF (List.finRange m) (right a b) y

theorem equality_iff (a b:Fin m→ℕ) (i:Fin m) (z:Var a b→Bool) :
    Holds (equality a b i) z ↔ z (left a b i)=z (right a b i) := by
  have tests : Holds (equality a b i) z ↔
      ((!z (left a b i)) || z (right a b i))=true ∧
      (z (left a b i) || !z (right a b i))=true := by
    simp only [Holds,equality,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
    simp only [clauseValue,List.any_cons,List.any_nil,Bool.or_false,literalValue]
    simp
  rw [tests]
  cases z (left a b i) <;> cases z (right a b i) <;> decide

theorem guards_iff {V:Type} (w:V) (n:ℕ) (f:Fin n→V) (z:V→Bool) :
    Holds (guards w n f) z ↔ (z w=false → ∀j,z (f j)=false) := by
  have tests : Holds (guards w n f) z ↔∀j:Fin n,(z w || !z (f j))=true := by
    constructor
    · intro h j
      have hc:=h _ (List.mem_map.mpr ⟨j,List.mem_finRange _,rfl⟩)
      simpa only [clauseValue,List.any_cons,List.any_nil,Bool.or_false,literalValue] using hc
    · intro h c hc
      obtain ⟨j,_,rfl⟩:=List.mem_map.mp hc
      simpa only [clauseValue,List.any_cons,List.any_nil,Bool.or_false,literalValue] using h j
  rw [tests]
  cases h:z w <;> simp

theorem full_iff (a b:Fin m→ℕ) (z:Var a b→Bool) : Holds (formula a b) z ↔
    ∀i,z (left a b i)=z (right a b i) ∧ (z (left a b i)=false→∀j,z (aux a b i j)=false) := by
  have blocks:Holds (formula a b) z ↔∀i,Holds (block a b i) z:=by
    simp [formula,Holds];aesop
  rw [blocks]
  apply forall_congr';intro i
  rw [block,holds_append,holds_append,equality_iff,guards_iff,guards_iff]
  constructor
  · rintro ⟨⟨eq,l⟩,r⟩
    refine ⟨eq,fun h j=>?_⟩
    cases j with
    | inl j=>exact l h j
    | inr j=>exact r (eq.symm.trans h) j
  · rintro ⟨e,h⟩
    exact ⟨⟨e,fun k j=>h k (.inl j)⟩,fun k j=>h (e.trans k) (.inr j)⟩

theorem pins_iff (a b:Fin m→ℕ) (x y:Fin m→Bool) (z:Var a b→Bool) :
    Holds (pinned a b x y) z ↔ Holds (formula a b) z ∧
      (∀i,z (left a b i)=x i) ∧ (∀i,z (right a b i)=y i) := by
  simp [pinned,holds_append,CountCNF.holds_pin]

def tag {A:Type} : Unit⊕A→Bool | .inl _=>false | .inr _=>true

def draw (a b:Fin m→ℕ) (u:State a b) (v:Var a b) : Bool:=
  match v with
  | ⟨i,.inl _⟩=>tag (u i)
  | ⟨i,.inr k⟩=>(u i).elim (fun _=>false) (fun f=>f k)

def read (a b:Fin m→ℕ) (z:Var a b→Bool) : State a b:=fun i=>
  if z (left a b i) then .inr (fun k=>z (aux a b i k)) else .inl ()

theorem draw_holds (a b:Fin m→ℕ) (u:State a b) : Holds (formula a b) (draw a b u) := by
  rw [full_iff];intro i
  refine ⟨rfl,?_⟩
  cases e:u i <;> simp [draw,left,aux,tag,e]

theorem reconstruct (a b:Fin m→ℕ) (z:Var a b→Bool) (h:Holds (formula a b) z) :
    draw a b (read a b z)=z := by
  have H:=(full_iff _ _ _).mp h
  funext ⟨i,t⟩
  rcases t with c|j
  · cases c
    · change tag (read a b z i)=z (left a b i)
      cases hz:z (left a b i) <;> simp [read,hz,tag]
    · change tag (read a b z i)=z (right a b i)
      rw [←(H i).1];cases hz:z (left a b i) <;> simp [read,hz,tag]
  · change ((read a b z i).elim (fun _=>false) (fun f=>f j))=z (aux a b i j)
    cases hz:z (left a b i) <;> simp [read,hz,(H i).2]

theorem read_draw (a b:Fin m→ℕ) (u:State a b) : read a b (draw a b u)=u := by
  funext i
  cases e:u i with
  | inl v=>cases v;simp [read,draw,left,tag,e]
  | inr f=>simp [read,draw,left,aux,tag,e]

def models (a b:Fin m→ℕ) : {z // Holds (formula a b) z}≃State a b where
  toFun z:=read a b z.val
  invFun u:=⟨draw a b u,draw_holds a b u⟩
  left_inv z:=Subtype.ext (reconstruct a b z.val z.property)
  right_inv:=read_draw a b

theorem free_count (a b:Fin m→ℕ) : Nat.card {z // Holds (formula a b) z}=
    ∏i:Fin m,(1+2^(a i+b i)) := by
  classical
  rw [Nat.card_congr (models a b),Nat.card_eq_fintype_card]
  simp [State,Aux,Fintype.card_pi]

theorem width (a b:Fin m→ℕ) (x y:Fin m→Bool) :
    ∀c∈pinned a b x y,c.length≤2 := by
  simp [pinned,formula,block,equality,guards,CountCNF.pinCNF]
  aesop

#print axioms models
#print axioms free_count
#print axioms width
end Paper7.DiagonalCNF
