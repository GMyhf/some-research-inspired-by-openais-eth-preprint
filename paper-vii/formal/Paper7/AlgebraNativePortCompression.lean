import Paper7.AlgebraNativePortReceiver

/-! Equation (4) for any actual source cut with linearly many crossed
pairs. The whole original physical input and its per-arc copy selection
are retained; the eventual threshold is uniform over all those choices. -/

namespace Paper7.NativePortGrid

open CopyCuts CorrelatedDegree FinitePrecision Filter
open scoped Topology

theorem compression (E A e C r D : ℕ) : ∀ᶠ N : ℕ in atTop,
    ∀(large : 2≤N) (k K m : ℕ) (fit : 4*k≤N) (σ : Equiv.Perm (Fin N))
      (pick : Fin k→Bool→Fin 3) (rep : Edge N→Fin K) (root : Fin N)
      (cut : Port N K→Bool) (ι : Fin m ↪ Fin k),
      (∀i,cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) false)≠
        cut (SwitchDigitCNF.pin large fit σ pick rep (ι i) true)) → N≤E*m →
      ∀(I : Type) [Fintype I] (message : I→Side cut false→ℤ) (c : ℕ) (L : List ℕ) (decision : Bool),
      max (max 1 c) 1+L.sum ≤ A*N^e → c≤C*(Nat.clog 2 N)^r →
      L.length+1≤D*Nat.clog 2 (Nat.clog 2 N) →
      (∀y : Side cut true,Controlled message c L 1
        (fun x=>(answer root decision (fill cut x y) : Word 1))) →
      2^(Nat.clog 2 N/(4*D*Nat.clog 2 (Nat.clog 2 N)))≤Fintype.card I+1 := by
  let H:=4+2*C+3*Nat.clog 2 (A+3)+3*(e+1)
  filter_upwards [NativeOneWay.polylog_dimension E H (max r 1) D] with N law
  intro large k K m fit σ pick rep root cut ι cross linear I _ message c L decision precision observation depth programs
  by_cases small : Fintype.card I≤N
  · have pairs : 1≤m := by
      by_contra! z
      have zero : m=0 := by omega
      simp only [zero,Nat.mul_zero] at linear
      omega
    have hi:=nonempty_message large fit σ pick rep root cut ι cross pairs I message c L decision programs
    have bound:=physical_log large fit σ pick rep root cut ι cross I hi message c L decision programs
    let P:=max (max 1 c) 1+L.sum
    let B:=4+2*c+3*Nat.clog 2 (2+Fintype.card I+P)
    have price : N≤E*(Fintype.card I+1)^(L.length+1)*B := by
      exact linear.trans ((Nat.mul_le_mul_left E bound).trans_eq (by dsimp [B,P];ring))
    exact law (Fintype.card I) L.length B price
      (NativeOneWay.receiver_polylog N (Fintype.card I) P c A e C r large small precision observation) depth
  · have pos:=Nat.clog_pos (by decide : 1<2) large
    have denominator : 1<4*D*Nat.clog 2 (Nat.clog 2 N) := by nlinarith
    have smaller := Nat.div_lt_self pos denominator
    have power := (Nat.lt_clog_iff_pow_lt (by decide : 1<2)).mp smaller
    exact power.le.trans (by omega)

#print axioms compression

end Paper7.NativePortGrid
