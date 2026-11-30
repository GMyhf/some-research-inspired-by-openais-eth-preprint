import Paper7.MainExactParityCircuit
import Paper7.NormalBarrierSparseWalshCIRegister
import Mathlib.Data.Nat.Size

/-! Public signs, unsigned numerators and positive denominators printed in
Newton order. Each iteration uses one doubling and one multiplication of
the shared previous pair. -/
namespace Paper7.MainExactParity
open NormalBarrier.SparseWalshCI.BitRows
open scoped BigOperators
structure Literal where
  neg:Bool
  num:ℕ
  den:ℕ
deriving DecidableEq

def Literal.value (v:Literal):ℚ:=(if v.neg then -(v.num:ℚ) else (v.num:ℚ))/(v.den:ℚ)
def record (j:ℕ):Literal:=⟨decide (Odd j),2^j,2*j.factorial⟩
theorem record_value (j:ℕ):(record j).value=scalar j:=by
  rcases Nat.even_or_odd j with h|h
  · have no:=Nat.not_odd_iff_even.mpr h
    simp [record,Literal.value,scalar,no,h.neg_pow]
  · simp [record,Literal.value,scalar,h,h.neg_pow]

def bitWidth (s:ℕ):=(s+1)*((s+1).size+1)+3
theorem fits {j s:ℕ} (hj:j≤s):(record j).num<2^bitWidth s ∧ (record j).den<2^bitWidth s:=by
  have num: j<bitWidth s:=by unfold bitWidth;nlinarith only [hj,Nat.zero_le ((s+1).size*s),Nat.zero_le (s+1).size]
  refine ⟨Nat.pow_lt_pow_right (by decide) num,?_⟩
  have small:j≤2^(s+1).size:=hj.trans ((Nat.le_succ _).trans (Nat.lt_size_self _).le)
  have bound:j.factorial≤2^((s+1).size*j):=
    j.factorial_le_pow.trans ((Nat.pow_le_pow_left small j).trans_eq (pow_mul ..).symm)
  change 2*j.factorial<_
  calc
    _≤2*2^((s+1).size*j):=Nat.mul_le_mul_left 2 bound
    _=2^((s+1).size*j+1):=by rw [pow_succ,Nat.mul_comm]
    _<_:=by
      apply Nat.pow_lt_pow_right (by decide)
      have le_:=Nat.mul_le_mul_left (s+1).size hj
      unfold bitWidth;nlinarith only [le_,Nat.zero_le s,Nat.zero_le (s+1).size]

def next (j:ℕ) (v:Literal):Literal:=⟨!v.neg,v.num+v.num,(j+1)*v.den⟩
theorem next_record (j:ℕ):next j (record j)=record (j+1):=by
  have sign:(!decide (Odd j))=decide (Odd (j+1)):=by
    by_cases h:Odd j <;> simp [Nat.odd_add_one,h,Nat.not_odd_iff_even.mp]
  simp only [next,record,sign,pow_succ,Nat.factorial_succ]
  congr 1 <;> ring

open NormalBarrier.SparseWalshCI
def nextBits (w j:ℕ) (v:Literal):Literal:=
  ⟨!v.neg,Register.add w v.num v.num,Register.mul w (j+1) v.den⟩
theorem nextBits_value {w j:ℕ}
    (num:(record (j+1)).num<2^w) (den:(record (j+1)).den<2^w):
    nextBits w j (record j)=record (j+1):=by
  rw [←next_record] at num den ⊢
  unfold nextBits
  rw [Register.add_read _ _ _ num,Register.mul_read _ _ _ den]
  rfl

structure Table where
  current:Literal
  reverseRows:List Literal
  bits:ℕ

def table (w:ℕ):ℕ→Table
  | 0=>⟨⟨false,1,2⟩,[⟨false,1,2⟩],2*w+1⟩
  | j+1=>let t:=table w j
         let x:=nextBits w j t.current
         ⟨x,x::t.reverseRows,t.bits+(code .add w).length+(code .mul w).length+3*w+2⟩
theorem table_values_of (w s:ℕ) (fit:∀j≤s,(record j).num<2^w ∧ (record j).den<2^w):
    (table w s).current=record s ∧
    (table w s).reverseRows=((List.range (s+1)).map record).reverse:=by
  induction s with
  | zero=>exact ⟨rfl,rfl⟩
  | succ j ih=>
    have eq:=ih (fun i hi=>fit i (Nat.le_succ_of_le hi))
    rw [table,eq.1,eq.2,nextBits_value (fit _ le_rfl).1 (fit _ le_rfl).2,List.range_succ (n:=j+1)]
    simp
theorem table_values (s:ℕ):(table (bitWidth s) s).current=record s ∧
    (table (bitWidth s) s).reverseRows=((List.range (s+1)).map record).reverse:=
  table_values_of _ _ (fun _ h=>fits h)

theorem table_bits (w s:ℕ):(table w s).bits≤(s+1)*(45*(w+1)^2):=by
  induction s with
  | zero=>change 2*w+1≤_;nlinarith only [Nat.zero_le (w*w)]
  | succ j ih=>
    change (table w j).bits+(code .add w).length+(code .mul w).length+3*w+2≤_
    rw [Nat.succ_mul]
    nlinarith only [ih,fee .add w,fee .mul w,Nat.zero_le (w*w)]

def publicRows (s:ℕ):List Literal:=(table (bitWidth s) s).reverseRows.reverse
theorem public_values (s:ℕ):(publicRows s).map Literal.value=(List.range (s+1)).map scalar:=by
  simp only [publicRows,(table_values ..).2,List.reverse_reverse,List.map_map]
  congr 1;funext i;exact record_value i

open FinitePrecision BitStream
def putLiteral (w:ℕ) (v:Literal) (tail:Tape):Tape:=v.neg::low w v.num (low w v.den tail)
def readLiteral (w:ℕ):Tape→Option (Literal×Tape)
  | []=>none
  | b::bs=>do
    let (n,bs)←readLow w bs
    let (d,bs)←readLow w bs
    return (⟨b,n,d⟩,bs)
theorem parsed {j s:ℕ} (h:j≤s) (tail:Tape):
    readLiteral (bitWidth s) (putLiteral (bitWidth s) (record j) tail)=some (record j,tail):=by
  simp [putLiteral,readLiteral,low_inverse _ _ (fits h).1,low_inverse _ _ (fits h).2]

def publicTape (s:ℕ):Tape:=(publicRows s).foldr (putLiteral (bitWidth s)) []
theorem tape_length (s:ℕ):(publicTape s).length=(s+1)*(2*bitWidth s+1):=by
  have line (vs:List Literal) (w:ℕ): (vs.foldr (putLiteral w) []).length=vs.length*(2*w+1):=by
    induction vs with
    | nil=>simp
    | cons v vs ih=>simp only [List.foldr_cons,putLiteral,List.length_cons,low_length,ih,Nat.succ_mul];omega
  rw [publicTape,line]
  simp only [publicRows,(table_values ..).2,List.reverse_reverse,List.length_map,List.length_range]

end Paper7.MainExactParity
#print axioms Paper7.MainExactParity.public_values
#print axioms Paper7.MainExactParity.table_bits
