import Paper7.AlgebraPermissionBalancedCut

/-! Exact finite contraction across arbitrarily many cut bonds, summed
over arbitrary internal assignments on each side. Independent branches
on the same external cut add their capacities by a sigma index. -/
namespace Paper7.PermissionBondPrice
open Finset CopyCuts PermissionBalancedFour PermissionBalancedCut PermissionBalancedMinor
open scoped Classical

/-- A general tensor-network cut. The two private index spaces can encode
all internal bond assignments on their side. Each local tensor still has
its own original table, and may ignore any of the displayed arguments. -/
structure Net (X Y R:Type) where
  ports:ℕ
  dimension:Fin ports→ℕ
  leftBlocks:ℕ
  rightBlocks:ℕ
  leftStates:ℕ
  rightStates:ℕ
  left:Fin leftBlocks→X→((i:Fin ports)→Fin (dimension i))→Fin leftStates→R
  right:Fin rightBlocks→Y→((i:Fin ports)→Fin (dimension i))→Fin rightStates→R

variable {X Y F:Type}
abbrev Key (A:Net X Y F):= (i:Fin A.ports)→Fin (A.dimension i)
def capacity (A:Net X Y F):ℕ:=∏i,A.dimension i
section Sum
variable [CommSemiring F]
def left (A:Net X Y F)(x:X)(j:Key A):F:=∑a,∏p,A.left p x j a
def right (A:Net X Y F)(y:Y)(j:Key A):F:=∑b,∏p,A.right p y j b
def contract (A:Net X Y F)(x:X)(y:Y):F:=∑j:Key A,∑a,∑b,(∏p,A.left p x j a)*(∏q,A.right q y j b)

theorem cut (A:Net X Y F)(x:X)(y:Y):contract A x y=∑j:Key A,left A x j*right A y j:=by
  unfold contract left right
  apply sum_congr rfl;intro q _
  rw [Finset.sum_mul];exact sum_congr rfl (fun a _=>(Finset.mul_sum ..).symm)

end Sum
variable [Field F]
theorem direct {U L M:Type} [Fintype U] [Fintype L] [Fintype M]
    (nets:U→Net X Y F)(r:L→X)(c:M→Y):
    (Matrix.of (fun l m=>∑u,contract (nets u) (r l) (c m))).rank≤∑u,capacity (nets u):=by
  let J:=(u:U)×Key (nets u)
  let P:Matrix L J F:=fun l j=>left (nets j.1) (r l) j.2
  let Q:Matrix J M F:=fun j m=>right (nets j.1) (c m) j.2
  have same:Matrix.of (fun l m=>∑u,contract (nets u) (r l) (c m))=P*Q:=by
    ext l m;change ∑u,contract (nets u) (r l) (c m)=∑j:J,P l j*Q j m
    dsimp only [J,P,Q]
    rw [Fintype.sum_sigma];simp only [cut]
  have count:Fintype.card J=∑u,capacity (nets u):=by simp [J,capacity,Fintype.card_pi]
  rw [same,←count];exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width

variable {N K:ℕ} (C:Fin N×Fin N→Bool)(root:Fin N)(j:Fin K)
theorem price {U:Type} [Fintype U](bal:Balanced C)(large:2≤N)(t:Target)
    (nets:U→Net (Side C false) (Side C true) F)
    (computes:∀x y,∑u,contract (nets u) x y=(value root j (fill C x y) t:F)):
    2^quota N≤∑u,capacity (nets u):=by
  obtain ⟨fit,σ,rank⟩:=grid C root j large bal
  let S:=HCSwitch.ring fit σ
  have bound:=direct nets (sideBits S C false) (sideBits S C true)
  have law:Matrix.of (fun x y=>∑u,contract (nets u) (sideBits S C false x) (sideBits S C true y))=
      restricted (F:=F) S C root j t:=Matrix.ext (fun x y=>computes _ _)
  rw [law,rank F t] at bound;exact bound

theorem one (bal:Balanced C)(large:2≤N)(t:Target)(net:Net (Side C false) (Side C true) F)
    (computes:∀x y,contract net x y=(value root j (fill C x y) t:F)):
    2^quota N≤∏i,net.dimension i:=by
  have h:=price C root j bal large t (fun _:Unit=>net) (fun x y=>by simpa using computes x y)
  simpa [capacity] using h

variable (large:2≤N)
include large in
theorem onTree (T:NormalBarrier.Delivery.Tree (Edge N))(unique:T.separate)(all:T.scope=univ):
    ∃A,T.Displays A ∧ ∀(t:Target)(net:Net (Side (paint A) false) (Side (paint A) true) F),
      (∀x y,contract net x y=(value root j (fill (paint A) x y) t:F))→2^quota N≤capacity net:=by
  have many:2≤Fintype.card (Edge N):=by rw [edge_card];exact (show 2=2*1 by decide) ▸ Nat.mul_le_mul large (by omega)
  obtain ⟨A,display,bal⟩:=T.balanced_edge unique all many
  exact ⟨A,display,fun t net h=>one (paint A) root j (paint_balanced A bal) large t net h⟩

#print axioms cut
#print axioms direct
#print axioms price
#print axioms onTree
end Paper7.PermissionBondPrice
