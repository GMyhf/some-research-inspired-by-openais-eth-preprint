import Paper7.MainGreedyHashPolynomials
import Paper7.FinitePrecisionBitStream
import Mathlib.Data.Nat.Log

/-! Charged materialization of the actual candidate polynomials, followed by
a self-delimiting binary interface. Every variable label occupies the fixed
width for the declared variable set. The unary list headers have separators
at every nesting level. -/
namespace Paper7.MainGreedy
open DefinitionalCNF

structure Built (α:Type) where
  out:α
  work:ℕ

def clauseJob {n:ℕ}:Clause (Fin n)→Built (SparsePoly n)
  | []=>⟨[[]],1⟩
  | l::ls=>let prev:=clauseJob ls
           ⟨grow l prev.out,prev.work+2*prev.out.length+2⟩

def clauseCap (k:ℕ):=3*(k+1)*2^k

theorem clause_job {n:ℕ} (C:Clause (Fin n)):(clauseJob C).out=expand C ∧ (clauseJob C).work≤clauseCap C.length:=by
  induction C with
  | nil=>simp [clauseJob,expand,clauseCap]
  | cons l ls ih=>
    simp only [clauseJob,expand,ih.1,List.length_cons]
    refine ⟨trivial,?_⟩
    have hh:=(expansion_size ls).1
    have pos:=Nat.two_pow_pos ls.length
    unfold clauseCap at *;rw [pow_succ];nlinarith [Nat.zero_le (ls.length*2^ls.length)]

def rowJob {m n:ℕ} (C:Fin m→Clause (Fin n)):Row m→Built (SparsePoly n)
  | []=>⟨[],1⟩
  | (e,c)::rs=>let tail:=rowJob C rs
                if c then let first:=clauseJob (C e)
                          ⟨first.out++tail.out,first.work+first.out.length+tail.work+2⟩
                else ⟨tail.out,tail.work+1⟩
def slotCap (k:ℕ):=clauseCap k+2^k+2

theorem row_job {m n:ℕ} (C:Fin m→Clause (Fin n)) (r:Row m) (k:ℕ) (hk:∀i,(C i).length≤k):
    (rowJob C r).out=equation C r ∧ (rowJob C r).work≤1+r.length*slotCap k:=by
  induction r with
  | nil=>simp [rowJob,equation]
  | cons ec rs ih=>
    rcases ec with ⟨e,b⟩;have ch:=clause_job (C e)
    have pw:=Nat.pow_le_pow_right (by decide:0<2) (hk e)
    have amount:=(expansion_size (C e)).1.trans pw
    have bound:clauseCap (C e).length≤clauseCap k:=Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ (hk e))) pw
    cases b <;>simp only [rowJob,Bool.false_eq_true,if_false,if_true,equation,List.flatMap_cons,
      List.nil_append,List.length_cons,ih.1,ch.1,Nat.add_one_mul,true_and]
    · have positive:1≤slotCap k:=by unfold slotCap;omega
      have tail:=ih.2;omega
    · have cost: (clauseJob (C e)).work+(expand (C e)).length+2≤slotCap k:=by
        unfold slotCap;have price:=ch.2.trans bound;omega
      have tail:=ih.2;omega

def matrixJob {m n:ℕ} (C:Fin m→Clause (Fin n)) :List (Row m)→Built (List (SparsePoly n))
  | []=>⟨[],1⟩
  | r::rs=>let a:=rowJob C r;let b:=matrixJob C rs
           ⟨a.out::b.out,a.work+b.work+1⟩

theorem matrix_job {m n:ℕ} (C:Fin m→Clause (Fin n)) (A:List (Row m)) (k L:ℕ) (hk:∀i,(C i).length≤k)
    (width:∀r∈A,r.length≤L):
    (matrixJob C A).out=A.map (equation C) ∧ (matrixJob C A).work≤1+A.length*(2+L*slotCap k):=by
  induction A with
  | nil=>simp [matrixJob]
  | cons r rs ih=>
    obtain ⟨done_,bound⟩:=ih (fun x hx=>width x (by simp [hx]))
    have h:=row_job C r k hk
    have size:=Nat.mul_le_mul_right (slotCap k) (width r (by simp))
    simp only [matrixJob,done_,h.1,List.map_cons,List.length_cons,Nat.add_one_mul,true_and];omega

def header (s:ℕ):List Bool:=List.replicate s true++[false]
def binaryList {α:Type} (f:α→List Bool) (xs:List α):List Bool:=header xs.length++xs.flatMap f
def nameBits {n:ℕ} (i:Fin n):List Bool:=BitStream.low (Nat.clog 2 n) i.val []
def word {n:ℕ} (A:List (SparsePoly n)):=binaryList (binaryList (binaryList nameBits)) A

theorem list_size {α:Type} (xs:List α) (f:α→List Bool) (bound:ℕ) (h:∀x∈xs,(f x).length≤bound):
    (binaryList f xs).length≤1+xs.length*(bound+1):=by
  have size:(xs.flatMap f).length≤xs.length*bound:=by
    induction xs with
    | nil=>simp
    | cons a xs ih=>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.add_one_mul]
      exact (Nat.add_le_add (h a (by simp)) (ih (fun z hz=>h z (by simp [hz])))).trans_eq (Nat.add_comm ..)
  simp only [binaryList,header,List.length_append,List.length_replicate,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_add_one];omega

def termBits (n k:ℕ):=1+k*(Nat.clog 2 n+1)
def rowBits (n k L:ℕ):=1+(2^k*L)*(termBits n k+1)
def sourceBits (n k L A:ℕ):=1+A*(rowBits n k L+1)

theorem byte_size {n m:ℕ} (C:Fin m→Clause (Fin n)) (A:List (Row m)) (k L:ℕ) (hk:∀i,(C i).length≤k)
    (width:∀r∈A,r.length≤L):(word (A.map (equation C))).length≤sourceBits n k L A.length:=by
  apply (list_size _ _ (rowBits n k L) _).trans_eq (by simp [sourceBits])
  rintro y hy;obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hy
  have size:=row_size C r k hk
  refine (list_size _ _ (termBits n k) ?_).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (size.1.trans (Nat.mul_le_mul_left _ (width r hr)))) 1)
  intro u hu
  refine (list_size _ _ (Nat.clog 2 n) ?_).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (size.2 u hu)) 1)
  intro i _;simp [nameBits,BitStream.low_length]

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.matrix_job
#print axioms Paper7.MainGreedy.byte_size
