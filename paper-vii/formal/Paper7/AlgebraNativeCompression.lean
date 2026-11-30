import Paper7.AlgebraNativeOneWayGrowth

/-! The source equation (4), with an explicit natural-logarithm rounding
and all sufficiently-large quantifiers, on the same ordinary CNF cut. -/

namespace Paper7.NativeOneWay

open CorrelatedDegree FinitePrecision CopyCuts PermissionBalancedFour PermissionBalancedCut Filter
open scoped Topology

theorem compression (A e C r D : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀(K : ℕ) (cut : Fin N×Fin N→Bool) (root : Fin N) (copy : Fin K),Balanced cut →
      ∀(I : Type) [Fintype I] (message : I→Side cut false→ℤ) (c : ℕ) (L : List ℕ) (decision : Bool),
      max (max 1 c) 1+L.sum ≤ A*N^e → c≤C*(Nat.clog 2 N)^r →
      L.length+1≤D*Nat.clog 2 (Nat.clog 2 N) →
      (∀y : Side cut true,Controlled message c L 1
        (fun x=>(answer root copy decision (fill cut x y) : Word 1))) →
      2^(Nat.clog 2 N/(4*D*Nat.clog 2 (Nat.clog 2 N)))≤Fintype.card I+1 := by
  let H:=4+2*C+3*Nat.clog 2 (A+3)+3*(e+1)
  filter_upwards [polylog_dimension 48 H (max r 1) D,eventually_ge_atTop 25] with N law large
  intro K cut root copy balanced I _ message c L decision precision observation depth programs
  by_cases small : Fintype.card I≤N
  · have hi:=nonempty_message cut root copy large balanced I message c L decision programs
    obtain ⟨_,_,_,lower⟩:=original cut root copy (by omega) balanced
    have bound:=lower I hi message c L decision programs
    let P:=max (max 1 c) 1+L.sum
    let B:=4+2*c+3*Nat.clog 2 (2+Fintype.card I+P)
    have linear : N≤48*quota N := by unfold quota;omega
    have price : N≤48*(Fintype.card I+1)^(L.length+1)*B := by
      exact linear.trans ((Nat.mul_le_mul_left 48 bound).trans_eq (by dsimp [B,P];ring))
    have bits : B≤H*(Nat.clog 2 N)^(max r 1) :=
      receiver_polylog N (Fintype.card I) P c A e C r (by omega) small precision observation
    exact law (Fintype.card I) L.length B price bits depth
  · have pos:=Nat.clog_pos (by decide : 1<2) (by omega : 2≤N)
    have denominator : 1<4*D*Nat.clog 2 (Nat.clog 2 N) := by nlinarith
    have smaller := Nat.div_lt_self pos denominator
    have power := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp smaller
    exact power.le.trans (by omega)

#print axioms compression

end Paper7.NativeOneWay
