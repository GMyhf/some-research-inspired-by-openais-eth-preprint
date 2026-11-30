import Paper7.AlgebraNativePortCompression

/-! One fixed original CNF restriction for every physical coordinate.
The number used by the receiver bound is its real number of crossed
switch pairs, before any signed-imbalance or equal-weight restriction. -/

namespace Paper7.NativePortGrid

open CopyCuts HCSwitch MixedDraw SourceSampling SwitchDigitCNF
open scoped Classical
noncomputable section

variable {Q : Type} [Fintype Q] [Nonempty Q] {N K : ℕ} [Nonempty (Fin K)]

theorem common (root : Fin N) (large : 2≤N) (cut : Q→Port N K→Bool)
    (lo : ∀q,(Fintype.card (Edge N) : ℚ)*K/10≤population (fun q e j=>cut q (e,j)) q)
    (hi : ∀q,population (fun q e j=>cut q (e,j)) q≤9*Fintype.card (Edge N)*K/10)
    (copyRoom : 100*Fintype.card Q≤N*(N-1))
    (k : ℕ) (room : 1000*(4*k+2)≤N) :
    ∃(rep : Edge N→Fin K) (fit : 4*k≤N) (σ : Equiv.Perm (Fin N)) (pick : Fin k→Bool→Fin 3),
      ∀q,∃(m : ℕ) (ι : Fin m ↪ Fin k),
        (∀i,cut q (pin large fit σ pick rep (ι i) false)≠cut q (pin large fit σ pick rep (ι i) true)) ∧
        k/16384≤m+Nat.clog 2 (Fintype.card Q) := by
  letI : Nonempty (Fin N) := ⟨root⟩
  obtain ⟨rep,balanced⟩ := CopyCuts.balanced (fun q e j=>cut q (e,j)) lo hi copyRoom
  let C:=CopyCuts.color (fun q e j=>cut q (e,j)) rep
  obtain ⟨fit,σ,pick,_,counted⟩:=MixedDraw.common_source root large rep C k balanced room
  refine ⟨rep,fit,σ,pick,?_⟩
  intro q
  let Cross := {i : Fin k // cut q (pin large fit σ pick rep i false)≠cut q (pin large fit σ pick rep i true)}
  let e:= (Fintype.equivFin Cross).symm
  let ι : Fin (Fintype.card Cross) ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  have cp (i : Fin k) (b : Bool) :
      C q (directed (ring fit σ) i (b,pick i b))=cut q (pin large fit σ pick rep i b) :=
    CopyCuts.on_edge (fun q e j=>cut q (e,j)) rep q (marked large fit σ pick i b)
  have eq : Fintype.card {i : Fin k // C q (directed (ring fit σ) i (false,pick i false))≠
      C q (directed (ring fit σ) i (true,pick i true))}=Fintype.card Cross := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun i=>by rw [cp,cp])
  exact ⟨Fintype.card Cross,ι,fun i=>(e i).property,by simpa only [eq] using counted q⟩

theorem linear_crossings (N m q : ℕ) (many : (N/8000)/16384≤m+q)
    (negligible : 262144000*(q+1)≤N) : N≤262144000*m := by omega

theorem common_linear (root : Fin N) (large : 4000≤N) (cut : Q→Port N K→Bool)
    (lo : ∀q,(Fintype.card (Edge N) : ℚ)*K/10≤population (fun q e j=>cut q (e,j)) q)
    (hi : ∀q,population (fun q e j=>cut q (e,j)) q≤9*Fintype.card (Edge N)*K/10)
    (copyRoom : 100*Fintype.card Q≤N*(N-1))
    (negligible : 262144000*(Nat.clog 2 (Fintype.card Q)+1)≤N) :
    ∃(rep : Edge N→Fin K) (fit : 4*(N/8000)≤N) (σ : Equiv.Perm (Fin N))
      (pick : Fin (N/8000)→Bool→Fin 3),∀q,∃(m : ℕ) (ι : Fin m ↪ Fin (N/8000)),
      (∀i,cut q (pin (by omega : 2≤N) fit σ pick rep (ι i) false)≠
        cut q (pin (by omega : 2≤N) fit σ pick rep (ι i) true)) ∧ N≤262144000*m := by
  obtain ⟨rep,fit,σ,pick,all⟩:=common root (by omega) cut lo hi copyRoom (N/8000) (by omega)
  refine ⟨rep,fit,σ,pick,fun q=>?_⟩
  obtain ⟨m,ι,cross,many⟩:=all q
  exact ⟨m,ι,cross,linear_crossings N m _ many negligible⟩

#print axioms common
#print axioms linear_crossings
#print axioms common_linear

end
end Paper7.NativePortGrid
