import Paper7.AlgebraNativeLayoutCuts
import Paper7.AlgebraTwoPrinted

/-! Linear crossings at every actual MAIN and Appendix-D coordinate
of the same printed CNF, from its original cell and collision hypotheses. -/

namespace Paper7.NativePrintedCuts

open NativePortGrid TwoPrinted CopyCuts SourceUnions HeavyWords RouteBias PhysicalCells
  DefinitionalCNF CNFCloning OccurrenceCycle OrdinaryPermissions Filter
open scoped Classical Topology
noncomputable section

variable {N u v : ℕ} {A : Type} [Fintype A] [DecidableEq A] [Nonempty A]
  {root : Fin N} {seed : Pins N→Bool}

local instance (N : ℕ) : Nonempty (Fin (printedK N)) :=
  Fin.pos_iff_nonempty.mp (PrintedWidths.positive_copies N)

set_option maxHeartbeats 1200000 in
theorem parameters (g : Layouts u v A root seed) (large : 2≤N)
    (printed : 200000≤Nat.clog 2 N) (main : MainLoad g) (many : 22≤Fintype.card A)
    (Δ : ℕ) (room : 2*(cellCount v)^2*Δ≤wires root seed) (collision : Collision g Δ) :
    (∀w,Fintype.card A^(u+1)*size (mainOwner g) w≤19*Fintype.card (Ports N)) ∧
    (∀w,64^(v+1)*size (appendixOwner g) w≤38*Fintype.card (Ports N)) ∧
    u+1+(v+1)≤16+8*Nat.clog 2 N := by
  have density:=PhysicalCells.printed_density root seed printed
  change 2*lengthSum (Host root seed)≤19*Fintype.card (Ports N) at density
  have cm (w : Word u A) : Fintype.card A^(u+1)*size (mainOwner g) w≤19*Fintype.card (Ports N) := by
    have h:=CellOwnership.marginal (inPos root seed) (mainCell g) (mainOwner g) (fun _=>rfl)
      (lengthSum (Host root seed)) (by simpa only [Fintype.card_fun,Fintype.card_fin] using main) w
    simpa only [Fintype.card_fun,Fintype.card_fin] using h.trans density
  have cd (w : Word v (Fin 64)) : 64^(v+1)*size (appendixOwner g) w≤38*Fintype.card (Ports N) := by
    have h:=CellOwnership.marginal (inWire root seed) (liveCell g) (appendixOwner g) (fun _=>rfl)
      (wires root seed) (by simpa only [Fintype.card_fun,Fintype.card_fin] using live_load g Δ room collision) w
    have budget : 2*wires root seed≤38*Fintype.card (Ports N) := by
      rw [wires,Fintype.card_prod,Fintype.card_bool,PhysicalCells.positions]
      omega
    simpa only [Fintype.card_fun,Fintype.card_fin] using h.trans budget
  have edgePositive : 0<Fintype.card (Edge N) := by
    rw [edge_card];exact Nat.mul_pos (by omega) (by omega)
  letI : Nonempty (Edge N) := Fintype.card_pos_iff.mp edgePositive
  let p : Ports N := Classical.arbitrary _
  have widthM : 2^(u+1)≤38*PhysicalCells.P (N:=N) (K:=printedK N) := by
    change 2^(u+1)≤38*Fintype.card (Ports N)
    have occ : 0<size (mainOwner g) (mainOwner g p) := Fintype.card_pos_iff.mpr ⟨p,rfl⟩
    exact ((Nat.pow_le_pow_left (by omega : 2≤Fintype.card A) _).trans
      (Nat.le_mul_of_pos_right _ occ)).trans ((cm _).trans (by omega))
  have widthD : 2^(v+1)≤38*PhysicalCells.P (N:=N) (K:=printedK N) := by
    have occ : 0<size (appendixOwner g) (appendixOwner g p) := Fintype.card_pos_iff.mpr ⟨p,rfl⟩
    exact ((Nat.pow_le_pow_left (by decide : 2≤64) _).trans
      (Nat.le_mul_of_pos_right _ occ)).trans (cd _)
  have lm:=PrintedWidths.log_width large widthM
  have ld:=PrintedWidths.log_width large widthD
  exact ⟨cm,cd,by omega⟩

theorem original (A : Type) [Fintype A] [DecidableEq A] [Nonempty A] (many : 22≤Fintype.card A) :
    ∀ᶠ N : ℕ in atTop,∀(u v : ℕ) (root : Fin N) (seed : Pins N→Bool) (g : Layouts u v A root seed),
      MainLoad g → ∀Δ,2*(cellCount v)^2*Δ≤wires root seed → Collision g Δ →
      ∃(U : Fin (u+1)→Finset A) (V : Fin (v+1)→Finset (Fin 64))
        (rep : Edge N→Fin (printedK N)) (fit : 4*(N/8000)≤N) (σ : Equiv.Perm (Fin N))
        (pick : Fin (N/8000)→Bool→Fin 3),∀q : Coordinates u v,
        ∃(m : ℕ) (ι : Fin m ↪ Fin (N/8000)),2≤N ∧
        (∀large : 2≤N,∀i,
          cut (mainOwner g) (appendixOwner g) U V q (SwitchDigitCNF.pin large fit σ pick rep (ι i) false)≠
          cut (mainOwner g) (appendixOwner g) U V q (SwitchDigitCNF.pin large fit σ pick rep (ι i) true)) ∧
        N≤262144000*m := by
  filter_upwards [PrintedWidths.eventual,MainSparse.clog_power_eventually (25*262144000) 1,
    eventually_ge_atTop 4000] with N printed growth large
  intro u v root seed g main Δ room collision
  obtain ⟨cm,cd,width⟩:=parameters g (by omega) printed.1 main many Δ room collision
  have logPositive : 1≤Nat.clog 2 N := by omega
  have qbound : u+1+(v+1)≤24*Nat.clog 2 N := by omega
  have cq : Nat.clog 2 (u+1+(v+1))≤u+1+(v+1) :=
    (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (Nat.le_of_lt Nat.lt_two_pow_self)
  simp only [pow_one] at growth
  have negligible : 262144000*(Nat.clog 2 (u+1+(v+1))+1)≤N := by omega
  have copyRoom : 100*(u+1+(v+1))≤N*(N-1) := by
    have small : 100*(u+1+(v+1))≤N := by omega
    exact small.trans (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨U,V,rep,fit,σ,pick,all⟩:=owner_coordinates root large (mainOwner g) (appendixOwner g)
    cm (by simpa only [Fintype.card_fin] using cd) many (by decide) copyRoom negligible
  refine ⟨U,V,rep,fit,σ,pick,fun q=>?_⟩
  obtain ⟨m,ι,cross,linear⟩:=all q
  exact ⟨m,ι,by omega,fun _=>cross,linear⟩

#print axioms parameters
#print axioms original

end
end Paper7.NativePrintedCuts
