import Paper7.QuadraticVerifierRankRows
import Mathlib.Data.List.OfFn

/-! The physical Boolean coefficient record of a dense quadratic row.
A mixed-coefficient probe scans the bit record; adding two rows reads
one bit from either tape and emits one output bit per position. -/

namespace Paper7.QuadraticVerifier.RankReduction.Tape
open scoped BigOperators

def bit (a : F) := decide (a=1)

theorem bit_add (a b : F) : bit (a+b)=Bool.xor (bit a) (bit b) := by
  rcases field_zero_or_one a with ha | ha <;> rcases field_zero_or_one b with hb | hb <;> subst a <;> subst b <;> decide

def quadAddr (i j : Fin n) := 1+n+i.val*n+j.val

theorem quadAddr_lt (i j : Fin n) : quadAddr i j<polyCells n := by
  have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
  simp only [Nat.succ_mul] at h
  unfold quadAddr polyCells
  omega

def atCell (q : Poly n) (k : ℕ) : Bool :=
  if k=0 then bit q.c
  else if inLin : k-1<n then bit (q.l ⟨k-1,inLin⟩)
  else if ok : k-1-n<n*n then
    let a := k-1-n
    have pos : 0<n := by
      by_contra! bad
      have hn : n=0 := by omega
      rw [hn,Nat.zero_mul] at ok
      exact Nat.not_lt_zero _ ok
    bit (q.q ⟨a/n,(Nat.div_lt_iff_lt_mul pos).mpr ok⟩ ⟨a%n,Nat.mod_lt _ pos⟩)
  else false

def encode (q : Poly n) : List Bool := List.ofFn (fun k : Fin (polyCells n) => atCell q k.val)

theorem encode_length (q : Poly n) : (encode q).length=polyCells n := List.length_ofFn

theorem at_quad (q : Poly n) (i j : Fin n) : atCell q (quadAddr i j)=bit (q.q i j) := by
  have positive : 0<n := Nat.zero_lt_of_lt i.isLt
  have low : quadAddr i j≠0 := by unfold quadAddr; omega
  have lin : ¬ quadAddr i j-1<n := by unfold quadAddr; omega
  have adr : quadAddr i j-1-n=i.val*n+j.val := by unfold quadAddr; omega
  have bound : i.val*n+j.val<n*n := by have := quadAddr_lt i j; unfold quadAddr polyCells at this; omega
  rw [atCell,if_neg low,dif_neg lin,dif_pos (adr ▸ bound)]
  dsimp only
  refine congrArg bit (congrArg₂ q.q (Fin.ext ?_) (Fin.ext ?_))
  · change (quadAddr i j-1-n)/n=i.val
    rw [adr,Nat.mul_comm i.val n,Nat.mul_add_div positive,Nat.div_eq_of_lt j.isLt,Nat.add_zero]
  · simp [adr,Nat.mod_eq_of_lt j.isLt]

def readAt : List Bool → ℕ → Bool × ℕ
  | [],_ => (false,0)
  | a::_,0 => (a,1)
  | _::tail,k+1 => let r := readAt tail k; (r.1,r.2+1)

theorem readAt_exact (xs : List Bool) (k : ℕ) (within : k<xs.length) : readAt xs k=(xs[k],k+1) := by
  induction xs generalizing k with
  | nil => simp at within
  | cons b bs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have inside : k<bs.length := by simpa using within
      simp only [readAt,ih k inside,List.getElem_cons_succ]

theorem read_quad (q : Poly n) (i j : Fin n) :
    readAt (encode q) (quadAddr i j)=(bit (q.q i j),quadAddr i j+1) := by
  rw [readAt_exact _ _ (by rw [encode_length]; exact quadAddr_lt _ _)]
  simp [encode,at_quad]

def mixedBit (t : Col n) (xs : List Bool) : Bool × ℕ :=
  if t.1=t.2 then (false,0) else
    let a := readAt xs (quadAddr t.1 t.2)
    let b := readAt xs (quadAddr t.2 t.1)
    (Bool.xor a.1 b.1,a.2+b.2+1)

theorem mixedBit_exact (q : Poly n) (t : Col n) :
    (mixedBit t (encode q)).1=bit (mixed q t) ∧ (mixedBit t (encode q)).2≤2*polyCells n+1 := by
  unfold mixedBit mixed
  split_ifs with h
  · exact ⟨rfl,Nat.zero_le _⟩
  · simp only [read_quad,bit_add,true_and]
    have := quadAddr_lt t.1 t.2
    have := quadAddr_lt t.2 t.1
    omega

def addBits : List Bool → List Bool → List Bool × ℕ
  | a::as,b::bs =>
    let t := addBits as bs
    (Bool.xor a b::t.1,t.2+3)
  | _,_ => ([],0)

theorem addBits_zip (a b : List Bool) (same : a.length=b.length) :
    (addBits a b).1=List.zipWith Bool.xor a b ∧ (addBits a b).2=3*a.length := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [addBits]
  | cons a as ih =>
    cases b with
    | nil => simp at same
    | cons b bs =>
      obtain ⟨xs,c⟩ := ih bs (by simpa using same)
      simp [addBits,xs,c,Nat.mul_succ]

theorem at_plus (p q : Poly n) (k : ℕ) : atCell (plus p q) k=Bool.xor (atCell p k) (atCell q k) := by
  simp only [atCell,plus,poly_c,poly_l,poly_q]
  split_ifs <;> simp [bit_add]

theorem addBits_exact (p q : Poly n) :
    addBits (encode p) (encode q)=(encode (plus p q),3*polyCells n) := by
  obtain ⟨bits,cost⟩ := addBits_zip (encode p) (encode q) (by simp [encode_length])
  refine Prod.ext ?_ (cost.trans (by rw [encode_length]))
  rw [bits]
  apply List.ext_getElem
  · simp [encode_length]
  · intro i hi hj; simp [encode,at_plus]

end Paper7.QuadraticVerifier.RankReduction.Tape

#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.mixedBit_exact
#print axioms Paper7.QuadraticVerifier.RankReduction.Tape.addBits_exact
