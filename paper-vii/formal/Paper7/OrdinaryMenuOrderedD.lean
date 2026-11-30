import Paper7.OrdinaryMenuOrderedExtents
import Paper7.OrdinaryMenuPaddedOwnedSource
import Paper7.OrdinaryMenuPaddedDSource

/-! The retained D owner is read at the clause end of the same physical
chronological unit. The optimizer is the actual two-endpoint chooser and
its degree hypotheses are discharged on the numerical core. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OrderedD
open DefinitionalCNF CNFCloning OrdinaryPermissions PhysicalCells TwoPrinted
open SourceUnions HeavyWords OrdinaryMenuCore.Padded OrderedExtents
open scoped Classical BigOperators
variable (p : Input) (places : Order (Position p.F))

theorem degrees (v : Fin p.n) : occurrences p.F v≤3 := by
  have h:=p.ready.1 v
  rw [NormalBarrier.CircuitOrdinary.occurrences_card] at h
  exact h

def cells (v : ℕ) : Position p.F×Bool→DWord v×DWord v :=
  NamedD.fullCell p.F (Order.fin p.n) places (2*(v+1))

def owner (v : ℕ) (keep : DOrder v) : CopyCuts.Port p.N p.k→Word v (Fin 64) :=
  injectedOwner p.F p.pins (cells p places v) keep

theorem collision (v : ℕ) (z : DWord v×DWord v) :
    ((size (cells p places v) z:ℚ)-(Fintype.card (Position p.F×Bool):ℚ)/cellCount v)^2≤
      2*Fintype.card (Position p.F×Bool)*3 :=
  NamedD.collision p.F (Order.fin p.n) places (2*(v+1)) (degrees p) p.ready.2.1 z

theorem cell_dimension (v : ℕ) : cellCount v=64^(2*(2*(v+1))) := by
  simp only [cellCount,DWord,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,←pow_add]
  congr 1;omega

theorem funded (v t : ℕ) (large : 2≤p.N) (schedule : p.ar=2*(v+1))
    (enough : 2*(Nat.clog 2 (1024*(2*t^2*3)+1)+2)≤Nat.clog 2 p.N) :
    2*t^2*(cellCount v)^2*3≤Fintype.card (Position p.F×Bool) := by
  rw [cell_dimension,←schedule]
  exact p.capacity t 3 large enough

theorem word_load (v t : ℕ) (keep : DOrder v) (positive : 0<t) (large : 2≤p.N)
    (schedule : p.ar=2*(v+1)) (copies : 1000000*(t+1)≤Nat.clog 2 p.N)
    (enough : 2*(Nat.clog 2 (1024*(2*t^2*3)+1)+2)≤Nat.clog 2 p.N) (z : Word v (Fin 64)) :
    t^2*(64^(v+1)*size (owner p places v keep) z)≤(t+1)*(18*t+1)*PhysicalCells.P (N:=p.N) (K:=p.k) :=
  injected_d_full p.F p.pins (cells p places v) keep t positive 3 (p.leading t large copies)
    (funded p v t large schedule enough) (collision p places v) z

theorem nineteen (v : ℕ) (keep : DOrder v) (large : 2≤p.N) (schedule : p.ar=2*(v+1))
    (copies : 101000000≤Nat.clog 2 p.N) (z : Word v (Fin 64)) :
    64^(v+1)*size (owner p places v keep) z≤19*PhysicalCells.P (N:=p.N) (K:=p.k) := by
  have expense : 2*(Nat.clog 2 (1024*(2*100^2*3)+1)+2)≤101000000 := by
    have log : Nat.clog 2 (1024*(2*100^2*3)+1)≤26 := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr (by decide)
    omega
  have h:=word_load p places v 100 keep (by decide) large schedule copies (expense.trans copies) z
  omega

end Paper7.OrdinaryMenuPublic.OrderedD
#print axioms Paper7.OrdinaryMenuPublic.OrderedD.word_load
#print axioms Paper7.OrdinaryMenuPublic.OrderedD.nineteen
