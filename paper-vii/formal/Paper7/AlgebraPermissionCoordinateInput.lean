import Paper7.AlgebraPermissionCoordinateGrid
import Paper7.NativeBinaryMemory
import Paper7.NativeBinaryView

/-! Actual input bytes: two jet arrays in degree/basis order and the
complete table in left/right/output order. The real input tape
recovers each named word at its computed address. -/
namespace Paper7.PermissionCoordinateInput
open NativeBinary WordSimulation.MultiTape Interpreter Flat FinitePrecision PermissionCoordinateGrid
open scoped BigOperators
def words (w n:ℕ) (x:ℕ→Word w):List Bool:=(List.range n).flatMap (fun i=>encode w (x i))
theorem enc_len (w:ℕ) (x:Word w):(encode w x).length=w:=by simp [encode,BitStream.low_length]
theorem bytes (w n:ℕ) (x:ℕ→Word w):(words w n x).length=n*w:=PermissionCoordinateBlocks.blocks_length _ _ _ (fun _=>enc_len _ _)

theorem field (w n a i:ℕ) (x:ℕ→Word w) (m:ℤ→Bool) (hi:i<n)
    (input:view m a (words w n x).length=words w n x):view m (a+w*i) w=encode w (x i):=by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    have split:words w (n+1) x=words w n x++encode w (x n):=by simp only [words,List.range_succ,List.flatMap_append,List.flatMap_singleton]
    rw [split] at input
    obtain ⟨first,last⟩:=view_split m a _ _ input
    by_cases h:i<n
    · exact ih i h first
    · have eq:i=n:=by omega
      subst i;simpa only [bytes,enc_len,Nat.mul_comm n w] using last

def xBlock (w ell e:ℕ) (x:ℕ→ℕ→Word w):=words w (ell*e) (fun z=>x (z/e) (z%e))
def table (w e:ℕ) (c:ℕ→ℕ→ℕ→Word w):=words w (e*e*e) (fun z=>c (z/e/e) ((z/e)%e) (z%e))
def data_ (w ell e:ℕ) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w):=
  xBlock w ell e x++(xBlock w ell e y++table w e c)

theorem digits (i j e:ℕ) (hj:j<e):(i*e+j)/e=i ∧ (i*e+j)%e=j:=by
  have pos:0<e:=by omega
  rw [Nat.mul_comm i e,Nat.mul_add_div pos,Nat.mul_add_mod,Nat.div_eq_of_lt hj,Nat.mod_eq_of_lt hj,Nat.add_zero]
  exact ⟨rfl,rfl⟩

theorem source (w ell e:ℕ) (x y:ℕ→ℕ→Word w) (c:ℕ→ℕ→ℕ→Word w):
    let xs:=data_ w ell e x y c
    xs.length=bank w ell e ∧
    (∀r i,r<ell → i<e → view (memory xs) (xAddr w e r i) w=encode w (x r i)) ∧
    (∀r j,r<ell → j<e → view (memory xs) (yAddr w ell e r j) w=encode w (y r j)) ∧
    ∀i j k,i<e → j<e → k<e → view (memory xs) (tAddr w ell e i j k) w=encode w (c i j k):=by
  let xs:=data_ w ell e x y c
  let m:=memory xs
  let X:=xBlock w ell e x
  let Y:=xBlock w ell e y
  let C:=table w e c
  have lenX:X.length=ell*e*w:=bytes ..;have lenY:Y.length=ell*e*w:=bytes ..
  have lenC:C.length=e*e*e*w:=bytes ..
  have input:view m 0 (X++(Y++C)).length=X++(Y++C):=memory_view _
  obtain ⟨hx,bc⟩:=view_split m 0 X (Y++C) input
  obtain ⟨hy,hc⟩:=view_split m (0+X.length) Y C bc
  dsimp only
  constructor
  · change (X++(Y++C)).length=bank w ell e
    rw [List.length_append,List.length_append,lenX,lenY,lenC];unfold bank;ring
  refine ⟨?_,?_,?_⟩
  · intro r i hr hi
    have use_:=field w (ell*e) 0 (r*e+i) (fun z=>x (z/e) (z%e)) m (address_lt _ _ _ _ hr hi) hx
    dsimp only at use_
    rw [(digits r i e hi).1,(digits r i e hi).2,Nat.zero_add] at use_;exact use_
  · intro r j hr hj
    have use_:=field w (ell*e) (0+X.length) (r*e+j) (fun z=>y (z/e) (z%e)) m (address_lt _ _ _ _ hr hj) hy
    dsimp only at use_
    rw [(digits r j e hj).1,(digits r j e hj).2,Nat.zero_add,lenX] at use_
    convert use_ using 2;unfold yAddr;ring
  · intro i j k hi hj hk
    have h:=address_lt _ _ _ _ (address_lt _ _ _ _ hi hj) hk
    have use_:=field w (e*e*e) (0+X.length+Y.length) ((i*e+j)*e+k)
      (fun z=>c (z/e/e) ((z/e)%e) (z%e)) m h hc
    dsimp only at use_
    rw [(digits (i*e+j) k e hk).1,(digits (i*e+j) k e hk).2,(digits i j e hj).1,(digits i j e hj).2,
      Nat.zero_add,lenX,lenY] at use_
    convert use_ using 2;unfold tAddr;ring

#print axioms field
#print axioms source
end Paper7.PermissionCoordinateInput
