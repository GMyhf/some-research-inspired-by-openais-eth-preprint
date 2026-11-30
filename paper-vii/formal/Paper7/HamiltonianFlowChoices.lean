import Paper7.HamiltonianResidualCut

/-! A local finite expansion of e requests for the same physical gate.
One choice gives two bounded child multiplicities, a power of the
homogenizing indeterminate, and one field scalar or input power. -/
noncomputable section
namespace Paper7.HamiltonianFlow
open SharedCircuit HamiltonianResidual MvPolynomial
open scoped BigOperators Classical
variable {I K:Type} [Field K] {n:ℕ}

structure Branch (I K:Type) (n:ℕ) where
  factor:K
  input:Option I
  exponent:ℕ
  shift:ℕ
  left:Option (Fin n)
  leftCount:ℕ
  right:Option (Fin n)
  rightCount:ℕ

def Branch.monomial (b:Branch I K n):P I K:=C b.factor * (b.input.elim 1 X)^b.exponent

def powRead (v:Fin n→U I K) (i:Option (Fin n)) (k:ℕ):U I K:=(i.elim 1 v)^k
def Branch.term (b:Branch I K n) (v:Fin n→U I K):U I K:=Polynomial.C b.monomial *
  Polynomial.X^b.shift * powRead v b.left b.leftCount * powRead v b.right b.rightCount

def zero_:Branch I K n:=⟨0,none,0,0,none,0,none,0⟩
def unary (c:K) (i:Fin n) (e:ℕ):Branch I K n:=⟨c,none,0,0,some i,e,none,0⟩
def both (c:K) (k:ℕ) (i:Fin n) (u:ℕ) (j:Fin n) (v:ℕ):Branch I K n:=⟨c,none,0,k,some i,u,some j,v⟩

def choice (g:ArithGate I K n) (base:Fin n→K) (e s l:ℕ):Branch I K n:=
  match g with
  | .input i=>if s=0 ∧ l=0 then ⟨1,some i,e,0,none,0,none,0⟩ else zero_
  | .constant _=>if s=0 ∧ l=0 ∧ e=0 then ⟨1,none,0,0,none,0,none,0⟩ else zero_
  | .oneMinus i=>if s=0 ∧ l=0 then unary ((-1)^e) i e else zero_
  | .add i j=>if s=e ∧ l≤e then both (e.choose l) 0 i l j (e-l) else zero_
  | .sub i j=>if s=e ∧ l≤e then both (((e.choose l:ℕ):K)*(-1)^(e-l)) 0 i l j (e-l) else zero_
  | .mul i j=>if l≤s ∧ s≤e then both ((e.choose s:K)*(s.choose l:K)*(base j)^l*(base i)^(s-l))
      (e-s) i (l+(e-s)) j ((s-l)+(e-s)) else zero_

theorem zero_term (x:Fin n→U I K):(zero_ (I:=I) (K:=K) (n:=n)).term x=0:=by simp [zero_,Branch.term,Branch.monomial]
theorem both_term (f:K) (k:ℕ) (i:Fin n) (a:ℕ) (j:Fin n) (b:ℕ) (x:Fin n→U I K):
    (both (I:=I) f k i a j b).term x=scalar f * Polynomial.X^k * (x i)^a * (x j)^b:=by
  simp [both,Branch.term,Branch.monomial,scalar,powRead,Option.elim]
theorem unary_term (f:K) (i:Fin n) (e:ℕ) (x:Fin n→U I K):
    (unary (I:=I) f i e).term x=scalar f*(x i)^e:=by
  simp [unary,Branch.term,Branch.monomial,scalar,powRead,Option.elim]

theorem two_sum (e:ℕ) (A B:U I K):
    (A+B)^e=∑l∈Finset.range (e+1),scalar (I:=I) (e.choose l:K)*A^l*B^(e-l):=by
  rw [add_pow];apply Finset.sum_congr rfl;intro l _;simp [scalar];ring

theorem diff_sum (e:ℕ) (A B:U I K):
    (A-B)^e=∑l∈Finset.range (e+1),scalar (I:=I) ((e.choose l:K)*(-1)^(e-l))*A^l*B^(e-l):=by
  rw [sub_eq_add_neg,add_pow];apply Finset.sum_congr rfl;intro l _;rw [show -B=(-1)*B by ring,mul_pow];simp only [scalar,map_mul,map_pow,map_natCast,map_neg,map_one];ring

theorem select_row {R:Type*} [AddCommMonoid R] (e target:ℕ) (ht:target≤e) (f:ℕ→ℕ→R)
    (off:∀s,s≠target→∀l,f s l=0):
    (∑s∈Finset.range (e+1),∑l∈Finset.range (s+1),f s l)=∑l∈Finset.range (target+1),f target l:=by
  apply Finset.sum_eq_single_of_mem target (Finset.mem_range.mpr (by omega))
  intro s _ ne;apply Finset.sum_eq_zero;intro l _;exact off s ne l

theorem finite_sum (g:ArithGate I K n) (v:Fin n→Value I K) (e:ℕ):
    ((gate g v).tail)^e=∑s∈Finset.range (e+1),∑l∈Finset.range (s+1),
      (choice g (fun i=>(v i).base) e s l).term (fun i=>(v i).tail):=by
  let a:=fun i=>(v i).tail
  cases g with
  | input i=>
    rw [select_row e 0 (by omega) _ (fun s h l=>by simp [choice,h,zero_term])]
    change (Polynomial.C (X i:P I K))^e=_
    simp [choice,Branch.term,Branch.monomial,powRead,Option.elim]
  | constant c=>
    rw [select_row e 0 (by omega) _ (fun s h l=>by simp [choice,h,zero_term])]
    change (0:U I K)^e=_
    by_cases eq:e=0
    · subst e;simp [choice,Branch.term,Branch.monomial,powRead,Option.elim]
    · simp [choice,eq,zero_term,zero_pow eq]
  | oneMinus i=>
    rw [select_row e 0 (by omega) _ (fun s h l=>by simp [choice,h,zero_term])]
    change (0-(v i).tail)^e=_
    rw [zero_sub,show -(v i).tail=(-1)*(v i).tail by ring,mul_pow]
    simp [choice,unary_term,scalar]
  | add i j=>
    rw [select_row e e le_rfl _ (fun s h l=>by simp [choice,h,zero_term])]
    rw [show (gate (.add i j) v).tail=a i+a j from rfl,two_sum]
    apply Finset.sum_congr rfl;intro l hl
    have le:l≤e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp [choice,le,both_term,a]
  | sub i j=>
    rw [select_row e e le_rfl _ (fun s h l=>by simp [choice,h,zero_term])]
    rw [show (gate (.sub i j) v).tail=a i-a j from rfl,diff_sum]
    apply Finset.sum_congr rfl;intro l hl
    have le:l≤e:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    simp [choice,le,both_term,a]
  | mul i j=>
    change (scalar (v j).base*a i+scalar (v i).base*a j+Polynomial.X*(a i*a j))^e=_
    rw [mixed];apply Finset.sum_congr rfl;intro s hs;apply Finset.sum_congr rfl;intro l hl
    rw [choice,if_pos ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hl),Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)⟩,both_term]
    simp [scalar,a]

end Paper7.HamiltonianFlow
#print axioms Paper7.HamiltonianFlow.finite_sum
