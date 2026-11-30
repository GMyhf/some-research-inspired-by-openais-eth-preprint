import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! A bilinear channel may first compute arbitrary vectors locally and
then contract its two coefficient vectors using an arbitrary fixed
matrix. Flattening its actual left coordinates gives an explicit
matrix factorization, including variable widths and empty channels. -/

namespace Paper7.CircuitBlocks.Channels
open Matrix
open scoped BigOperators Matrix

structure Channel (R X Y : Type) where
  leftWidth : ℕ
  rightWidth : ℕ
  left : X→Fin leftWidth→R
  right : Y→Fin rightWidth→R
  form : Matrix (Fin leftWidth) (Fin rightWidth) R

def Channel.value [CommSemiring R] (a : Channel R X Y) (x : X) (y : Y) : R :=
  ∑i,a.left x i*(∑j,a.form i j*a.right y j)

def Channel.map [CommSemiring R] [CommSemiring S] (f : R→+*S) (a : Channel R X Y) : Channel S X Y :=
  ⟨a.leftWidth,a.rightWidth,fun x i => f (a.left x i),fun y j => f (a.right y j),a.form.map f⟩

theorem Channel.map_value [CommSemiring R] [CommSemiring S] (f : R→+*S) (a : Channel R X Y) (x : X) (y : Y) :
    (a.map f).value x y=f (a.value x y) := by simp [map,value]

variable {X Y T F : Type} {J : T→Type} [Fintype T] [∀t,Fintype (J t)] [Fintype X] [Fintype Y] [Field F]

def kernel [CommSemiring R] (A : (t : T)→J t→Channel R X Y) : Matrix X Y R :=
  fun x y => ∑t,∑i,(A t i).value x y

omit [Fintype X] in
theorem rank_bound (A : (t : T)→J t→Channel F X Y) :
    (kernel A).rank≤∑t,∑i,(A t i).leftWidth := by
  classical
  let K := (t : T) × (i : J t) × Fin (A t i).leftWidth
  let L : Matrix X K F := fun x k => (A k.1 k.2.1).left x k.2.2
  let R : Matrix K Y F := fun k y => ∑j,(A k.1 k.2.1).form k.2.2 j*(A k.1 k.2.1).right y j
  have factor : kernel A=L*R := by
    ext x y
    simp [kernel,Matrix.mul_apply,L,R,K,Fintype.sum_sigma,Channel.value]
  rw [factor]
  exact (Matrix.rank_mul_le_left L R).trans (by simpa [K,Fintype.card_sigma] using L.rank_le_card_width)

abbrev State (b : ℕ) := Fin b→Bool

theorem equality_bound {J : State r→Type} [∀t,Fintype (J t)]
    (A : (t : State r)→J t→Channel F (State b) (State b))
    (exact : ∀x y,kernel A x y=if x=y then 1 else 0) (D : ℕ)
    (cap : ∀t,(∑i,(A t i).leftWidth)≤D) : 2^b≤2^r*D := by
  classical
  have iden : kernel A=1 := by ext x y; exact (exact x y).trans (Matrix.one_apply ..).symm
  have ub := rank_bound A
  rw [iden,Matrix.rank_one] at ub
  exact (show Fintype.card (State b)=2^b by simp [State]).ge.trans
    (ub.trans ((Finset.sum_le_sum (fun t _ => cap t)).trans_eq (by simp [State])))

theorem equality_under_map {R : Type} [CommSemiring R] {J : State r→Type} [∀t,Fintype (J t)]
    (f : R→+*F) (A : (t : State r)→J t→Channel R (State b) (State b))
    (exact : ∀x y,kernel A x y=if x=y then 1 else 0)
    (D : ℕ) (cap : ∀t,(∑i,(A t i).leftWidth)≤D) : 2^b≤2^r*D := by
  classical
  apply equality_bound (F:=F) (fun t i => (A t i).map f) _ D cap
  intro x y
  have push : kernel (fun t i => (A t i).map f) x y=f (kernel A x y) := by simp [kernel,Channel.map_value]
  rw [push,exact]
  split <;> simp

theorem integer_bound {J : State r→Type} [∀t,Fintype (J t)]
    (A : (t : State r)→J t→Channel ℤ (State b) (State b))
    (exact : ∀x y,kernel A x y=if x=y then 1 else 0)
    (D : ℕ) (cap : ∀t,(∑i,(A t i).leftWidth)≤D) : 2^b≤2^r*D :=
  equality_under_map (F:=ZMod 2) (Int.castRingHom _) A exact D cap

theorem binary_ring_bound {J : State r→Type} [∀t,Fintype (J t)] (p : ℕ)
    (A : (t : State r)→J t→Channel (ZMod (2^(p+1))) (State b) (State b))
    (exact : ∀x y,kernel A x y=if x=y then 1 else 0)
    (D : ℕ) (cap : ∀t,(∑i,(A t i).leftWidth)≤D) : 2^b≤2^r*D :=
  equality_under_map (F:=ZMod 2) (ZMod.castHom (show 2∣2^(p+1) by simp [pow_succ]) _) A exact D cap

end Paper7.CircuitBlocks.Channels
#print axioms Paper7.CircuitBlocks.Channels.equality_bound
#print axioms Paper7.CircuitBlocks.Channels.binary_ring_bound
