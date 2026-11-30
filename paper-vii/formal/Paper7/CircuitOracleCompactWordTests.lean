import Paper7.CircuitOracleCompactLex

namespace Paper7.CircuitLanguages.Relativized.CompactWords
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Preparation.ResidueVerdict

def location (p h : Term k):=(p.times (.constant 3)).plus h
def readLane (p : Term k) (h : ℕ):Formula k:=.bit (location p (.constant h))
def lane (m : ℤ→Bool) (p h : ℕ):=m (p*3+h:ℕ)
theorem read (p : Term k) (h : ℕ) (v : Fin k→ℕ) (m : ℤ→Bool):
    (readLane p h).value v m=lane m (p.eval v) h:=by
  simp only [readLane,UniformTableau.bit_value,location,Term.plus,Term.eval,Bin.eval,Term.times_value,lane]
theorem read_safe (p : Term k) (h : ℕ) (v : Fin k→ℕ) (K : ℕ) (ht:p.eval v*3+h<K):(readLane p h).safe v K:=by
  change (location p (.constant h)).eval v<K
  simpa only [location,Term.plus,Term.eval,Bin.eval,Term.times_value] using ht
def index_ (k : ℕ):Term (k+1):=.var (Fin.last k)
def equalBit (a b j : Term k):=Formula.binary (· == ·) (readLane (a.plus j) 2) (readLane (b.plus j) 2)
def equal (a b B : Term k):=every B (equalBit a.up b.up (index_ k))
def digits (m : ℤ→Bool) (a B : ℕ) (i : Fin B):=lane m (a+i.val) 2

theorem equal_iff (a b B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (equal a b B).value v m=true↔digits m (a.eval v) (B.eval v)=digits m (b.eval v) (B.eval v):=by
  rw [equal,every_iff,funext_iff]
  simp only [equalBit,Formula.binary_value,read,Term.plus,Term.eval,Bin.eval,Term.lifted,index_,extend,Fin.lastCases_last,beq_iff_eq,digits]
  exact ⟨fun h i=>h i.val i.isLt,fun h i hi=>h ⟨i,hi⟩⟩

theorem equal_safe (a b B : Term k) (v : Fin k→ℕ) (K : ℕ)
    (ha:(a.eval v+B.eval v)*3+2≤K) (hb:(b.eval v+B.eval v)*3+2≤K):(equal a b B).safe v K:=by
  apply every_safe
  intro j hi
  constructor <;>apply read_safe <;>simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_,extend,Fin.lastCases_last] <;>omega

def firstDifference (a b j : Term k):Formula k:=
  Formula.binary (· && ·) (Formula.binary (fun x y=>!x && y) (readLane (a.plus j) 2) (readLane (b.plus j) 2)) (equal a b j)
def smaller (a b B : Term k):Formula k:=.any B (firstDifference a.up b.up (index_ k))

theorem less_iff (a b B : Term k) (v : Fin k→ℕ) (m : ℤ→Bool):
    (smaller a b B).value v m=true↔FiniteThreshold.number (digits m (a.eval v) (B.eval v))<FiniteThreshold.number (digits m (b.eval v) (B.eval v)):=by
  rw [←lex_numeric]
  have prior (j : ℕ):(equal a.up b.up (index_ k)).value (extend v j) m=true ↔ ∀i : Fin j,lane m (a.eval v+i.val) 2=lane m (b.eval v+i.val) 2:=by
    rw [equal_iff,Term.lifted,Term.lifted,show (index_ k).eval (extend v j)=j by simp [index_,Term.eval,extend],funext_iff];rfl
  simp only [smaller,Formula.any_value,List.any_eq_true,List.mem_range,firstDifference,Formula.binary_value,Bool.and_eq_true,
    Bool.not_eq_true',read,Term.plus,Term.eval,Bin.eval,Term.lifted,index_,extend,Fin.lastCases_last,digits,Lex]
  constructor
  · rintro ⟨j,hj,⟨one,two⟩,before⟩;exact ⟨⟨j,hj⟩,one,two,fun i hi=>(prior j).mp before ⟨i.val,hi⟩⟩
  · rintro ⟨j,one,two,before⟩
    exact ⟨j.val,j.isLt,⟨one,two⟩,(prior j.val).mpr (fun i=>before ⟨i.val,i.isLt.trans j.isLt⟩ i.isLt)⟩

theorem less_safe (a b B : Term k) (v : Fin k→ℕ) (K : ℕ)
    (ha:(a.eval v+B.eval v)*3+2≤K) (hb:(b.eval v+B.eval v)*3+2≤K):(smaller a b B).safe v K:=by
  apply (Formula.any_safe ..).mpr
  intro j hj
  constructor
  · constructor <;>apply read_safe <;>simp only [Term.plus,Term.eval,Bin.eval,Term.lifted,index_,extend,Fin.lastCases_last] <;>omega
  · apply equal_safe <;>simp only [Term.lifted,index_,Term.eval,extend,Fin.lastCases_last] <;>omega
end Paper7.CircuitLanguages.Relativized.CompactWords
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.less_iff
#print axioms Paper7.CircuitLanguages.Relativized.CompactWords.less_safe



