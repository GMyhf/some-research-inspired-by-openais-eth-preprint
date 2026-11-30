import Paper7.AlgebraNativePrintedCuts

/-! Source equation (4) directly on the original printed MAIN and D
owner coordinates, with the same CNF restriction for all coordinates. -/

namespace Paper7.NativePrintedCuts

open NativePortGrid TwoPrinted CopyCuts HeavyWords RouteBias PhysicalCells CorrelatedDegree
  FinitePrecision Filter
open scoped Classical Topology
noncomputable section

theorem compression (Labels : Type) [Fintype Labels] [DecidableEq Labels] [Nonempty Labels]
    (many : 22≤Fintype.card Labels) (A e C r D : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀(u v : ℕ) (root : Fin N) (seed : Pins N→Bool) (g : Layouts u v Labels root seed),
      MainLoad g → ∀Δ,2*(cellCount v)^2*Δ≤wires root seed → Collision g Δ →
      ∃(U : Fin (u+1)→Finset Labels) (V : Fin (v+1)→Finset (Fin 64))
        (rep : Edge N→Fin (printedK N)) (fit : 4*(N/8000)≤N) (σ : Equiv.Perm (Fin N))
        (pick : Fin (N/8000)→Bool→Fin 3),
        (∀q : Coordinates u v,∃(m : ℕ) (ι : Fin m ↪ Fin (N/8000)),2≤N ∧
          (∀large : 2≤N,∀i,
            cut (mainOwner g) (appendixOwner g) U V q (SwitchDigitCNF.pin large fit σ pick rep (ι i) false)≠
            cut (mainOwner g) (appendixOwner g) U V q (SwitchDigitCNF.pin large fit σ pick rep (ι i) true)) ∧
          N≤262144000*m) ∧
        ∀q : Coordinates u v,∀(I : Type) [Fintype I]
          (message : I→Side (cut (mainOwner g) (appendixOwner g) U V q) false→ℤ)
          (c : ℕ) (L : List ℕ) (decision : Bool),
          max (max 1 c) 1+L.sum≤A*N^e → c≤C*(Nat.clog 2 N)^r →
          L.length+1≤D*Nat.clog 2 (Nat.clog 2 N) →
          (∀y : Side (cut (mainOwner g) (appendixOwner g) U V q) true,Controlled message c L 1
            (fun x=>(answer root decision (fill (cut (mainOwner g) (appendixOwner g) U V q) x y) : Word 1))) →
          2^(Nat.clog 2 N/(4*D*Nat.clog 2 (Nat.clog 2 N)))≤Fintype.card I+1 := by
  filter_upwards [original Labels many,NativePortGrid.compression 262144000 A e C r D] with N source obstruction
  intro u v root seed g main Δ room collision
  obtain ⟨U,V,rep,fit,σ,pick,all⟩:=source u v root seed g main Δ room collision
  refine ⟨U,V,rep,fit,σ,pick,all,fun q I _ message c L decision precision observation depth programs=>?_⟩
  obtain ⟨m,ι,large,cross,linear⟩:=all q
  exact obstruction large (N/8000) (printedK N) m fit σ pick rep root
    (cut (mainOwner g) (appendixOwner g) U V q) ι (cross large) linear I message c L decision
    precision observation depth programs

#print axioms compression

end
end Paper7.NativePrintedCuts
