import Paper7.FinitePrecisionBitStream
import Paper7.DefinitionalCNF

/-! Self-delimited lists and CNF files. A clause can be empty, repeated
literals retain their order, and the Boolean sign is recorded explicitly. -/

namespace Paper7.BitStream

variable {X : Type}

def putList (c : Codec X) : List X → Tape → Tape
  | [],tail=>false::tail
  | x::xs,tail=>true::c.put x (putList c xs tail)

def listSize (c : Codec X) : List X → ℕ
  | []=>1
  | x::xs=>1+c.size x+listSize c xs

theorem list_length (c : Codec X) (xs : List X) (tail : Tape) :
    (putList c xs tail).length=listSize c xs+tail.length := by
  induction xs with
  | nil=>simp [putList,listSize,Nat.add_comm]
  | cons x xs ih=>simp only [putList,listSize,List.length_cons,c.length_put,ih]; omega

theorem list_height (c : Codec X) (xs : List X) : xs.length<listSize c xs := by
  induction xs with
  | nil=>simp [listSize]
  | cons x xs ih=>simp only [List.length_cons,listSize]; omega

def readList (c : Codec X) : ℕ → Tape → Option (List X × Tape)
  | _,[]=>none
  | _,false::ys=>some ([],ys)
  | 0,true::_=>none
  | n+1,true::ys=>do
    let (x,zs) ← c.parse ys
    let (xs,tail) ← readList c n zs
    return (x::xs,tail)

theorem list_inverse (c : Codec X) (xs : List X) (tail : Tape) (n : ℕ) (hn : xs.length≤n) :
    readList c n (putList c xs tail)=some (xs,tail) := by
  induction xs generalizing n with
  | nil=>cases n <;> rfl
  | cons x xs ih=>
    cases n with
    | zero=>simp at hn
    | succ n=>simp [putList,readList,c.parse_put,ih n (by simpa using hn)]

def sequence (c : Codec X) : Codec (List X) where
  put := putList c
  parse := fun xs=>readList c xs.length xs
  size := listSize c
  parse_put := by intro xs tail; apply list_inverse; rw [list_length]; have :=list_height c xs; omega
  length_put := list_length c

theorem list_price (c : Codec X) (xs : List X) :
    listSize c xs=1+xs.length+(xs.map c.size).sum := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only [listSize,List.length_cons,List.map_cons,List.sum_cons,ih]; omega

theorem list_uniform (c : Codec X) (xs : List X) (k : ℕ) (h:∀x∈xs,c.size x≤k) :
    listSize c xs≤1+(k+1)*xs.length := by
  induction xs with
  | nil=>simp [listSize]
  | cons x xs ih=>
    have hx:=h x (by simp)
    have ht:=ih (fun y hy=>h y (by simp [hy]))
    simp only [listSize,List.length_cons,Nat.mul_succ]; omega

def formula (a : Codec X) : Codec (DefinitionalCNF.CNF X) := sequence (sequence (a.pair .flag))

theorem formula_price (a : Codec X) (F : DefinitionalCNF.CNF X) (w : ℕ)
    (hw : ∀v,a.size v≤w) :
    (formula a).size F≤1+2*F.length+(w+2)*(F.map List.length).sum := by
  induction F with
  | nil=>simp [formula,sequence,listSize]
  | cons C F ih=>
    have ch:=list_uniform (a.pair .flag) C (w+1) (fun l _=>Nat.add_le_add_right (hw l.1) 1)
    change listSize (a.pair .flag) C≤1+(w+2)*C.length at ch
    change 1+listSize (a.pair .flag) C+(formula a).size F≤_
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add]
    omega

theorem width_three (a : Codec X) (F : DefinitionalCNF.CNF X) (w : ℕ)
    (hw : ∀v,a.size v≤w) (h : ∀C∈F,C.length≤3) :
    (formula a).size F≤1+(3*w+8)*F.length := by
  have hL : (F.map List.length).sum≤3*F.length := by
    induction F with
    | nil=>simp
    | cons c F ih=>
      have hc:=h c (by simp)
      have ht:=ih (fun t ht=>h t (by simp [ht]))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]; omega
  have t := Nat.mul_le_mul_left (w+2) hL
  calc
    _≤_:=formula_price a F w hw
    _≤1+2*F.length+(w+2)*(3*F.length):=Nat.add_le_add_left t _
    _=_:=by ring

def finiteFile : Codec ((n:ℕ)×DefinitionalCNF.CNF (Fin n)) :=
  header.sigma (fun n=>formula (address n))

theorem file_round_trip (n:ℕ) (F:DefinitionalCNF.CNF (Fin n)) :
    finiteFile.parse (finiteFile.bits ⟨n,F⟩)=some (⟨n,F⟩,[]) :=finiteFile.parse_bits _

theorem file_price (n:ℕ) (F:DefinitionalCNF.CNF (Fin n)) (h:∀C∈F,C.length≤3) :
    finiteFile.size ⟨n,F⟩≤2*addressWidth (n+1)+2+(3*addressWidth n+8)*F.length := by
  have hc:=width_three (address n) F (addressWidth n) (fun _=>le_rfl) h
  change 2*addressWidth (n+1)+1+(formula (address n)).size F≤_
  omega

#print axioms file_round_trip
#print axioms file_price

end Paper7.BitStream
