import Paper7.WordMultiTapeEmitterDifference

/-! Expression compilation introduces and later clears only a fixed
number of physical heads. Nested arithmetic operands retain their
original coordinates while intermediate values are billed. -/
namespace Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter

inductive Bin where | plus | stride | minus
inductive Term (k : ℕ) where
  | var (i : Fin k) | constant (n : ℕ) | bin (op : Bin) (x y : Term k)

def Bin.eval : Bin→ℕ→ℕ→ℕ
  | .plus,a,b=>a+b | .stride,a,b=>a*(b+1) | .minus,a,b=>a-b
def Bin.scalar (o : Bin) (i j : Fin k) : Scalar k:=match o with | .plus=>sum i j | .stride=>Emitter.stride i j | .minus=>Emitter.minus i j
theorem bin_value (o : Bin) (i j : Fin k) (v : Fin k→ℕ) : (o.scalar i j).value v=o.eval (v i) (v j):=by cases o <;> rfl

def Term.eval (v : Fin k→ℕ) : Term k→ℕ
  | .var i=>v i | .constant n=>n | .bin op x y=>op.eval (x.eval v) (y.eval v)

def Term.plus (x y : Term k):=Term.bin .plus x y
def Term.minus (x y : Term k):=Term.bin .minus x y
def Term.times (x y : Term k):=(Term.bin .stride x y).minus x
theorem Term.times_value (x y : Term k) (v : Fin k→ℕ) : (x.times y).eval v=x.eval v*y.eval v:=by
  change x.eval v*(y.eval v+1)-x.eval v=_;simp [Nat.mul_add]

def forget2 (k : ℕ) : Fin (k+1)→Fin (k+3):=Fin.lastCases (Fin.last (k+2)) (fun i=>i.castSucc.castSucc.castSucc)

theorem forget_values (v : Fin k→ℕ) (x y z : ℕ) : extend (extend (extend v x) y) z ∘ forget2 k=extend v z:=by
  funext i;refine Fin.lastCases ?_ (fun j=>?_) i <;> simp [forget2,extend,Function.comp_apply]

theorem under (v : Fin k→ℕ) (x : ℕ) (e : Fin n→Fin k) : extend v x ∘ (Fin.castSucc ∘ e)=v ∘ e:=by
  funext i;simp [extend]

def introduce (E : Term n) {k : ℕ} (p : Fin n→Fin k) (A : Printer Z (k+1)) : Printer Z k:=
  match E with
  | .var i=>bind (shift (p i) 0) A
  | .constant c=>bind (literal c) A
  | .bin op x y=>introduce x p (introduce y (Fin.castSucc ∘ p)
      (bind (op.scalar (Fin.last k).castSucc (Fin.last (k+1))) (pull (forget2 k) A)))

theorem introduced (E : Term n) {k : ℕ} (p : Fin n→Fin k) (A : Printer Z (k+1)) (v : Fin k→ℕ) :
    (introduce E p A).text v=A.text (extend v (E.eval (v ∘ p))):=by
  induction E generalizing k with
  | var i=>rfl
  | constant c=>rfl
  | bin op x y ih jh=>
    simp only [introduce,ih,jh,under,bind,pull,bin_value]
    simp only [extend,Fin.lastCases_castSucc,Fin.lastCases_last]
    rw [forget_values];rfl

def withTerm (E : Term k) (A : Printer Z (k+1)):=introduce E id A
theorem term_value (E : Term k) (A : Printer Z (k+1)) (v : Fin k→ℕ) :
    (withTerm E A).text v=A.text (extend v (E.eval v)):=introduced E id A v

end Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter
#print axioms Paper7.WordSimulation.MultiTape.CounterCode.Stmt.Emitter.introduced
