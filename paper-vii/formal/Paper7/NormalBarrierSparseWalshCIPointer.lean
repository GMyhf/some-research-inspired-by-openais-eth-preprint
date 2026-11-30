import Paper7.NormalBarrierSparseWalshCIAddress
import Paper7.NormalBarrierSparseWalshCIRegister

/-! Addressed word storage implemented by walking a binary address.
Each read and persistent write visits exactly one path. A lookup of
the updated location returns the assigned packed bit vector. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Pointer
open Work

inductive Node (A : Type) where
  | nil
  | leaf (v : A)
  | fork (l r : Node A)

def branch : Node A→Node A×Node A
  | .fork x y=>(x,y)
  | _=>(.nil,.nil)

def read (m : Node A) : List Bool→Job (Option A)
  | []=>((match m with | .leaf x=>some x | _=>none),1)
  | b::bs=>
    let p:=branch m
    let r:=read (if b then p.2 else p.1) bs
    (r.1,r.2+1)

def write (m : Node A) (v : A) : List Bool→Job (Node A)
  | []=>(.leaf v,1)
  | b::bs=>
    let p:=branch m
    if b then
      let r:=write p.2 v bs;(.fork p.1 r.1,r.2+1)
    else let l:=write p.1 v bs;(.fork l.1 p.2,l.2+1)

theorem reads (m : Node A) (bs : List Bool) : (read m bs).2=bs.length+1 := by
  induction bs generalizing m with | nil=>rfl | cons b bs ih=>simp [read,ih]
theorem writes (m : Node A) (v : A) (bs : List Bool) : (write m v bs).2=bs.length+1 := by
  induction bs generalizing m with | nil=>rfl | cons b bs ih=>cases b <;> simp [write,ih]

theorem after_write (m : Node A) (v : A) (xs ys : List Bool) (len : xs.length=ys.length) :
    (read (write m v xs).1 ys).1=if xs=ys then some v else (read m ys).1 := by
  induction xs generalizing m ys with
  | nil=>cases ys with | nil=>rfl | cons h t=>simp at len
  | cons b xs ih=>
    cases ys with
    | nil=>simp at len
    | cons c ys=>
      have short:xs.length=ys.length:=by simpa using len
      cases b <;> cases c <;> simp [write,read,branch,ih _ ys short]

def address {W : ℕ} (i : Fin (2^W)) := BitStream.low W i.val []
theorem injective {W : ℕ} : Function.Injective (@address W) := by
  intro x y e
  have eq:=congrArg Register.digits e
  change Register.digits (BitStream.low W x.val [])=Register.digits (BitStream.low W y.val []) at eq
  rw [Register.low_read _ _ x.isLt,Register.low_read _ _ y.isLt] at eq
  exact Fin.ext eq

def get (m : Node (Vector Bool W)) (i : Fin (2^W)) := read m (address i)
def put (m : Node (Vector Bool W)) (i : Fin (2^W)) (v : Vector Bool W) := write m v (address i)

theorem get_put (m : Node (Vector Bool W)) (i j : Fin (2^W)) (v : Vector Bool W) :
    (get (put m i v).1 j).1=if i=j then some v else (get m j).1 := by
  unfold get put
  rw [after_write _ _ _ _ (by simp [address,BitStream.low_length])]
  simp only [injective.eq_iff]

theorem fees (m : Node (Vector Bool W)) (i : Fin (2^W)) (v : Vector Bool W) :
    (get m i).2=W+1 ∧ (put m i v).2=W+1 := by simp [get,put,reads,writes,address,BitStream.low_length]

end Paper7.NormalBarrier.SparseWalshCI.Pointer
#print axioms Paper7.NormalBarrier.SparseWalshCI.Pointer.get_put
#print axioms Paper7.NormalBarrier.SparseWalshCI.Pointer.fees
