import Paper7.MainGreedyHashMass
import Paper7.DefinitionalCNF
import Mathlib.Data.ZMod.Basic

/-! An explicit list of F₂ monomials for each actual candidate row on the
original declared variables. Repeated probe indices and repeated monomials
are evaluated by addition in F₂. -/
namespace Paper7.MainGreedy
open DefinitionalCNF

abbrev SparsePoly (n:ℕ):=List (List (Fin n))
def bit (b:Bool):ZMod 2:=if b then 1 else 0
theorem bit_xor (a b:Bool):bit (xor a b)=bit a+bit b:=by cases a <;>cases b <;>decide

def mon {n:ℕ} (x:Fin n→Bool) (xs:List (Fin n)):ZMod 2:=(xs.map (fun j=>bit (x j))).prod
def eval {n:ℕ} (x:Fin n→Bool) (f:SparsePoly n):ZMod 2:=(f.map (mon x)).sum

def grow {n:ℕ} (l:Literal (Fin n)) (f:SparsePoly n):SparsePoly n:=
  if l.2 then f++f.map (l.1::·) else f.map (l.1::·)
def expand {n:ℕ}:Clause (Fin n)→SparsePoly n
  | []=>[[]]
  | l::ls=>grow l (expand ls)

theorem scaled {n:ℕ} (x:Fin n→Bool) (i:Fin n) (f:SparsePoly n):eval x (f.map (i::·))=bit (x i)*eval x f:=by
  induction f with
  | nil=>simp [eval]
  | cons m ms ih=>change bit (x i)*mon x m+eval x (ms.map (i::·))=_*(_+eval x ms);rw [ih,mul_add]

theorem grow_value {n:ℕ} (x:Fin n→Bool) (l:Literal (Fin n)) (f:SparsePoly n):
    eval x (grow l f)=bit (!(literalValue x l))*eval x f:=by
  rcases l with ⟨i,b⟩
  cases b with
  | false=>simpa [grow,literalValue] using scaled x i f
  | true=>
    change eval x (f++f.map (i::·))=bit (!(x i))*eval x f
    rw [show eval x (f++f.map (i::·))=eval x f+eval x (f.map (i::·)) by simp [eval],scaled]
    cases h:x i <;>simp [bit];rw [←two_mul,show (2:ZMod 2)=0 by decide,zero_mul]

theorem expanded {n:ℕ} (x:Fin n→Bool) (c:Clause (Fin n)):
    eval x (expand c)=bit (!(clauseValue x c)):=by
  induction c with
  | nil=>rfl
  | cons l ls ih=>rw [expand,grow_value,ih]
                  change bit (!(literalValue x l))*bit (!(clauseValue x ls))=bit (!(literalValue x l || clauseValue x ls))
                  cases literalValue x l <;>cases clauseValue x ls <;>decide

theorem expansion_size {n:ℕ} (c:Clause (Fin n)):(expand c).length≤2^c.length ∧ ∀u∈expand c,u.length≤c.length:=by
  induction c with
  | nil=>simp [expand]
  | cons l ls ih=>
    constructor
    · cases h:l.2 <;>simp [expand,grow,h,pow_succ] <;>omega
    · intro u hu;cases h:l.2 <;>simp [expand,grow,h] at hu
      · obtain ⟨x,hx,rfl⟩:=hu;simpa using ih.2 x hx
      · rcases hu with h|⟨x,hx,rfl⟩
        · exact (ih.2 u h).trans (Nat.le_succ _)
        · simpa using ih.2 x hx

def equation {n m:ℕ} (C:Fin m→Clause (Fin n)) (r:Row m):SparsePoly n:=
  r.flatMap (fun ec=>if ec.2 then expand (C ec.1) else [])
def violation {n m:ℕ} (C:Fin m→Clause (Fin n)) (x:Fin n→Bool) (e:Fin m):Bool:=!(clauseValue x (C e))

theorem append_value {n:ℕ} (x:Fin n→Bool) (f g:SparsePoly n):eval x (f++g)=eval x f+eval x g:=by simp [eval]
theorem equation_value {n m:ℕ} (C:Fin m→Clause (Fin n)) (x:Fin n→Bool) (r:Row m):
    eval x (equation C r)=bit (parity (violation C x) r):=by
  induction r with
  | nil=>rfl
  | cons ec rs ih=>
    rcases ec with ⟨e,c⟩;cases c with
    | false=>exact ih
    | true=>change eval x (expand (C e)++equation C rs)=bit (xor (violation C x e) (parity (violation C x) rs))
            rw [append_value,expanded,ih,bit_xor];rfl

theorem row_size {n m:ℕ} (C:Fin m→Clause (Fin n)) (r:Row m) (k:ℕ) (bound:∀e,(C e).length≤k):
    (equation C r).length≤2^k*r.length ∧ ∀u∈equation C r,u.length≤k:=by
  induction r with
  | nil=>simp [equation]
  | cons ec rs ih=>
    rcases ec with ⟨e,c⟩;have one:=expansion_size (C e)
    have amt:=one.1.trans (Nat.pow_le_pow_right (by decide) (bound e))
    cases c with
    | false=>exact ⟨ih.1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),ih.2⟩
    | true=>
      change (expand (C e)++equation C rs).length≤_ ∧ _
      constructor
      · rw [List.length_append,List.length_cons,Nat.mul_add_one];omega
      · intro u hu;rcases List.mem_append.mp hu with h|h
        · exact (one.2 _ h).trans (bound e)
        · exact ih.2 _ h

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.equation_value
#print axioms Paper7.MainGreedy.row_size
