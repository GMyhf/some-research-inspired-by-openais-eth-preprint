import Paper7.DNNFExplicitCounterMod

namespace Paper7.DNNF.Explicit.CounterBank
open WordSimulation.MultiTape.CounterCode Stmt

structure Env where
  modulus : ℕ
  x : ℕ
  y : ℕ
  rows : ℕ
  columns : ℕ

def bank (e : Env) (u gap todo : ℕ) (out : List Z) : Store Z 12 :=
  ⟨![e.modulus,e.x,e.y,e.rows,e.columns,u,gap,todo,0,0,0,e.modulus-1],out⟩

def layout : WordSimulation.MultiTape.Placement.Layout 5 12 where
  slot:=![0,5,6,7,8]
  lookup j:=if j=0 then some 0 else if j=5 then some 1 else if j=6 then some 2
    else if j=7 then some 3 else if j=8 then some 4 else none
  lookup_slot:=by intro i;fin_cases i <;> decide
  slot_lookup:=by intro j i h;fin_cases j <;> fin_cases i <;> simp_all

theorem fill_bank (e : Env) (u todo : ℕ) (out : List Z) :
    Stmt.Placement.fill layout (bank e 0 0 0 out).reg (Counter.state e.modulus u todo out)=
      bank e u (e.modulus-u) todo out := by
  ext j
  · fin_cases j <;> rfl
  · rfl

def modular : Stmt Z 12 := Stmt.Placement.rename layout Counter.modular

theorem modular_run (e : Env) (t : ℕ) (out : List Z) (positive : 0<e.modulus) :
    ∃c,c≤(9*e.modulus+8)*t+1 ∧
      Does modular (bank e 0 e.modulus t out) c
        (bank e (t%e.modulus) (e.modulus-t%e.modulus) 0 out) := by
  obtain ⟨c,bound,actual⟩:=Counter.modular_exact e.modulus 0 t out positive
  have placed:=Stmt.Placement.exact actual layout (bank e 0 0 0 out).reg
  refine ⟨c,bound,?_⟩
  simpa only [modular,fill_bank,Nat.sub_zero,Nat.zero_add] using placed

def source (b : Bool) : Fin 12 := if b then 2 else 1
def inputValue (e : Env) (b : Bool) := if b then e.y else e.x

theorem copy_input (e : Env) (b : Bool) (u gap t : ℕ) (out : List Z) :
    Does (copyAdd (source b) 7 8) (bank e u gap t out) (7*inputValue e b+2)
      (bank e u gap (t+inputValue e b) out) := by
  have actual:=copied (bank e u gap t out) (source b) 7 8
    (by cases b <;> decide) (by cases b <;> decide) (by decide) rfl
  convert actual using 1
  · cases b <;> rfl
  · ext j
    · fin_cases j <;> cases b <;> simp [bank,source,inputValue,Store.set,update]
    · rfl

def accumulate : List Bool→Stmt Z 12
  | []=>.skip
  | b::bs=>.seq (copyAdd (source b) 7 8) (accumulate bs)

def inputSum (e : Env) : List Bool→ℕ
  | []=>0 | b::bs=>inputValue e b+inputSum e bs

def inputCost (e : Env) : List Bool→ℕ
  | []=>1 | b::bs=>7*inputValue e b+2+inputCost e bs

theorem accumulated (e : Env) (bs : List Bool) (u gap t : ℕ) (out : List Z) :
    Does (accumulate bs) (bank e u gap t out) (inputCost e bs)
      (bank e u gap (t+inputSum e bs) out) := by
  induction bs generalizing t with
  | nil=>simpa only [accumulate,inputCost,inputSum,Nat.add_zero] using Does.skip (bank e u gap t out)
  | cons b bs ih=>
    simpa only [accumulate,inputCost,inputSum,Nat.add_assoc] using
      Does.seq (copy_input e b u gap t out) (ih (t+inputValue e b))

theorem sums_bound (e : Env) (bs : List Bool) (hx : e.x<e.modulus) (hy : e.y<e.modulus) :
    inputSum e bs≤bs.length*e.modulus ∧ inputCost e bs≤bs.length*(7*e.modulus+2)+1 := by
  induction bs with
  | nil=>simp [inputSum,inputCost]
  | cons b bs ih=>
    have h:inputValue e b≤e.modulus:=by cases b <;> dsimp [inputValue] <;> omega
    simp only [inputSum,inputCost,List.length_cons]
    constructor <;> nlinarith [ih.1,ih.2]

def extra (b : Bool) : Stmt Z 12 := if b then .inc 7 else .skip

theorem extra_run (e : Env) (b : Bool) (u gap t : ℕ) (out : List Z) :
    Does (extra b) (bank e u gap t out) 1 (bank e u gap (t+b.toNat) out) := by
  cases b
  · simpa only [extra,Bool.false_eq_true,↓reduceIte,Bool.toNat_false,Nat.add_zero] using Does.skip (bank e u gap t out)
  · convert Does.inc (bank e u gap t out) 7 using 1
    ext j
    · fin_cases j <;> simp [bank,update]
    · rfl

def sumProgram (bs : List Bool) (b : Bool) : Stmt Z 12 :=
  .seq (copyAdd 0 6 8) (.seq (accumulate bs) (.seq (extra b) modular))

theorem sum_run (e : Env) (bs : List Bool) (b : Bool) (out : List Z)
    (hx : e.x<e.modulus) (hy : e.y<e.modulus) (short : bs.length≤2) :
    ∃c,c≤64*(e.modulus+1)^2 ∧
      Does (sumProgram bs b) (bank e 0 0 0 out) c
        (bank e ((inputSum e bs+b.toNat)%e.modulus)
          (e.modulus-(inputSum e bs+b.toNat)%e.modulus) 0 out) := by
  have first:Does (copyAdd 0 6 8) (bank e 0 0 0 out) (7*e.modulus+2)
      (bank e 0 e.modulus 0 out):=by
    convert copied (bank e 0 0 0 out) 0 6 8 (by decide) (by decide) (by decide) rfl using 1
    ext j
    · fin_cases j <;> simp [bank,Store.set,update]
    · rfl
  have second:=accumulated e bs 0 e.modulus 0 out
  simp only [Nat.zero_add] at second
  have third:=extra_run e b 0 e.modulus (inputSum e bs) out
  obtain ⟨c,bound,fourth⟩:=modular_run e (inputSum e bs+b.toNat) out (by omega)
  refine ⟨7*e.modulus+2+(inputCost e bs+(1+c)),?_,Does.seq first (Does.seq second (Does.seq third fourth))⟩
  obtain ⟨sumBound,costBound⟩:=sums_bound e bs hx hy
  have total:inputSum e bs+b.toNat≤2*e.modulus+1:=by
    have bit:=Bool.toNat_le b
    nlinarith
  have costs:inputCost e bs≤2*(7*e.modulus+2)+1:=by nlinarith
  have cap:=Nat.mul_le_mul_left (9*e.modulus+8) total
  nlinarith

def clearWork : Stmt Z 12 := .seq (clear 5) (clear 6)

theorem clear_run (e : Env) (u : ℕ) (out : List Z) (small : u≤e.modulus) :
    Does clearWork (bank e u (e.modulus-u) 0 out) (2*e.modulus+2) (bank e 0 0 0 out) := by
  let S:=bank e u (e.modulus-u) 0 out
  have first:=cleared S 5
  have second:=cleared (S.set 5 0) 6
  have time:(2*S.reg 5+1)+(2*(S.set 5 0).reg 6+1)=2*e.modulus+2:=by
    simp [S,bank,Store.set,update]
    omega
  have final:(S.set 5 0).set 6 0=bank e 0 0 0 out:=by
    ext j
    · fin_cases j <;> simp [S,bank,Store.set,update]
    · rfl
  simpa only [clearWork,time,final] using Does.seq first second

#print axioms sum_run
#print axioms clear_run
end Paper7.DNNF.Explicit.CounterBank
