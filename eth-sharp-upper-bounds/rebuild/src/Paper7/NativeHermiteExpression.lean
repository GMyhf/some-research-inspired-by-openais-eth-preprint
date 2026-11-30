import Paper7.NativeHermiteRegisterProgram

/-! Bounded public products and sums over genuine signed input words.
The immutable input bank and the accumulator have separate addresses
through every nested loop. -/
namespace Paper7.NativeHermiteMachine
open WordSimulation.MultiTape Interpreter Flat CounterCode.Stmt.Emitter
open scoped BigOperators

inductive Recipe:ℕ→Type where
  | read (address:Term k):Recipe k
  | binary (op:Fin 16) (x y:Recipe k):Recipe k
  | fold (prod:Bool) (n:Term k) (item:Recipe (k+1)):Recipe k
  | equals (x y:Term k) (yes no:Recipe k):Recipe k

def neutral (prod:Bool):ℤ:=if prod then 1 else 0
def combining (prod:Bool):Fin 16:=if prod then 2 else 0
def aggregate (prod:Bool) (n:ℕ) (f:ℕ→ℤ):ℤ:=if prod then ∏i∈Finset.range n,f i else ∑i∈Finset.range n,f i

theorem starting (prod:Bool) (f:ℕ→ℤ):aggregate prod 0 f=neutral prod:=by cases prod <;>simp [aggregate,neutral]
theorem advancing (prod:Bool) (n:ℕ) (f:ℕ→ℤ):
    aggregate prod (n+1) f=operation (combining prod) (aggregate prod n f) (f n):=by
  cases prod <;>simp [aggregate,operation,combining,Finset.sum_range_succ,Finset.prod_range_succ]

def Recipe.value:{k:ℕ}→Recipe k→(Fin k→ℕ)→(ℕ→ℤ)→ℤ
  | _,.read i,v,s=>s (i.eval v)
  | _,.binary op x y,v,s=>operation op (x.value v s) (y.value v s)
  | _,.fold prod n item,v,s=>aggregate prod (n.eval v) (fun i=>item.value (extend v i) s)
  | _,.equals x y a b,v,s=>if x.eval v=y.eval v then a.value v s else b.value v s

def Recipe.Legal:{k:ℕ}→Recipe k→(Fin k→ℕ)→ℕ→Prop
  | _,.read i,v,B=>i.eval v<B
  | _,.binary _ x y,v,B=>x.Legal v B ∧ y.Legal v B
  | _,.fold _ n item,v,B=>∀i<n.eval v,item.Legal (extend v i) B
  | _,.equals x y a b,v,B=>if x.eval v=y.eval v then a.Legal v B else b.Legal v B

def addi (d:Term k) (i:ℕ):Term k:=d.plus (.constant i)
def getWord (i d:Term k):Family k:=.gate i (.constant 0) d 0
def Recipe.program:{k:ℕ}→Recipe k→Term k→Family k
  | _,.read i,d=>getWord i d
  | _,.binary op x y,d=>.seq (x.program (addi d 1)) (.seq (y.program (addi d 2)) (.gate (addi d 1) (addi d 2) d op))
  | _,.fold prod n item,d=>
    .seq (getWord (.constant (if prod then 1 else 0)) d) (.each n
      (.seq (item.program (addi d.up 1)) (.gate d.up (addi d.up 1) d.up (combining prod))))
  | _,.equals x y a b,d=>.branch x y (a.program d) (b.program d)

def Preserves (s t:ℕ→ℤ) (B:ℕ):Prop:=∀i<B,t i=s i

theorem trans_keep {s t u:ℕ→ℤ} {B C:ℕ} (a:Preserves s t B) (b:Preserves t u C) (h:B≤C):Preserves s u B:=
  fun i hi=>(b i (hi.trans_le h)).trans (a i hi)

theorem gate (x y d:ℕ) (op:Fin 16) (s:ℕ→ℤ):
    let out:=integerRun [⟨x,y,d,op⟩] s
    Preserves s out d ∧ out d=operation op (s x) (s y):=by
  refine ⟨fun j hj=>if_neg (Nat.ne_of_lt hj),if_pos rfl⟩

theorem gather {d n:ℕ} (mode:Bool) (f:ℕ→ℤ) (pieces:ℕ→List Row) (s₀ s:ℕ→ℤ) {B:ℕ}
    (room:B≤d) (raw:Preserves s₀ s B) (init:s d=neutral mode)
    (body:∀i<n,∀t:ℕ→ℤ,Preserves s₀ t B→
      let out:=integerRun (pieces i) t
      Preserves t out d ∧ out d=operation (combining mode) (t d) (f i)):
    let out:=integerRun ((List.range n).flatMap pieces) s
    Preserves s out d ∧ out d=aggregate mode n f:=by
  induction n with
  | zero=>exact ⟨fun _ _=>rfl,init.trans (starting mode f).symm⟩
  | succ n ih=>
    let now:=integerRun ((List.range n).flatMap pieces) s
    obtain ⟨kept,sofar⟩:=ih (fun i hi=>body i (by omega))
    have next:=body n (Nat.lt_succ_self _) now (trans_keep raw kept room)
    simp only [List.range_succ,List.flatMap_append,List.flatMap_singleton,appended]
    exact ⟨trans_keep kept next.1 le_rfl,next.2.trans ((congrArg (fun z=>operation (combining mode) z (f n)) sofar).trans (advancing mode n f).symm)⟩

end Paper7.NativeHermiteMachine
#print axioms Paper7.NativeHermiteMachine.gather
