import Paper7.QuadraticVerifierPhysicalRelayExact

namespace Paper7.CircuitBlocks.Boundary.Socket
open WordSimulation.MultiTape CounterCode.Stmt.Emitter RecordSource
open CircuitLanguages.Preparation

theorem indexed (i j:Fin a) (h l:Fin b):TrackPairs.index i h=TrackPairs.index j l↔ i=j ∧ h=l:=by
  change finProdFinEquiv (i,h)=finProdFinEquiv (j,l)↔_
  rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]

def dataLane (F:Family k) (s:FamilyFile.Selection k):=
  TrackPairs.index (TrackPairs.index (FamilyDecision.slot (FamilyFile.text F s) 3) (0:Fin 4)) (0:Fin 2)

theorem public_bits (P:Printer Sym k) (v:Fin k→ℕ) (m:ℤ→Bool) (i:Fin (k+P.scratch+5)) (z:ℤ) (h:Fin 8):
    (FamilyDecision.boot P v m).tape i z h=
    if i=FamilyDecision.slot P 3 ∧ h=0 then m z else (FamilyDecision.boot P v (fun _=>false)).tape i z h:=by
  have addr:(FamilyDecision.slot P 3).val=k+P.scratch+3:=rfl
  have same:i=FamilyDecision.slot P 3↔i.val=k+P.scratch+3:=by rw [←addr];exact Fin.ext_iff
  rw [FamilyDecision.seed_cells,FamilyDecision.seed_cells];simp only [same]
  by_cases reg:i.val<k
  · simp [reg,show i.val≠k+P.scratch+3 by omega]
  · simp only [dif_neg reg];split_ifs <;>rfl

theorem marked_bits (C:Config q k 2) (o j:Fin k) (z:ℤ) (a h:Fin 2):
    (FamilyFile.Home.initial C o).tape (TrackPairs.index j a) z h=if a=0 then C.tape j z h else false:=by
  change FamilyFile.Home.medium o C FamilyFile.Home.zeroes (TrackPairs.coordinates (TrackPairs.index j a)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index j a)).2 h)=_
  rw [TrackPairs.coordinates_index];fin_cases a <;>fin_cases h <;>simp +decide [FamilyFile.Home.medium,FamilyFile.Home.zeroes] <;>rfl

theorem initial_bits (F:Family k) (s:FamilyFile.Selection k) (v:Fin k→ℕ) (m:ℤ→Bool) (i) (z:ℤ) (h:Fin 2):
    (FamilyFile.boot F s v m).tape i z h=if i=dataLane F s ∧ h=0 then m z else (FamilyFile.boot F s v (fun _=>false)).tape i z h:=by
  let P:=FamilyFile.text F s;let slot:=FamilyDecision.slot P 3
  let a:=TrackPairs.coordinates i;let c:=TrackPairs.coordinates a.1
  have at_:TrackPairs.index (TrackPairs.index c.1 c.2) a.2=i:=by rw [TrackPairs.index_coordinates,TrackPairs.index_coordinates]
  rw [←at_];unfold FamilyFile.boot
  rw [marked_bits,marked_bits]
  change (if a.2=0 then (FamilyDecision.boot P v m).tape (TrackPairs.coordinates (TrackPairs.index c.1 c.2)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index c.1 c.2)).2 h) else false)=_
  rw [TrackPairs.coordinates_index,public_bits]
  change (if a.2=0 then (if c.1=slot ∧ TrackPairs.index c.2 h=0 then m z else _) else false)=
    if TrackPairs.index (TrackPairs.index c.1 c.2) a.2=TrackPairs.index (TrackPairs.index slot 0) 0 ∧ h=0 then m z else
      (if a.2=0 then (FamilyDecision.boot P v (fun _=>false)).tape (TrackPairs.coordinates (TrackPairs.index c.1 c.2)).1 z (TrackPairs.index (TrackPairs.coordinates (TrackPairs.index c.1 c.2)).2 h) else false)
  have bit0:TrackPairs.index c.2 h=0↔c.2=0 ∧ h=0:=indexed c.2 (0:Fin 4) h (0:Fin 2)
  simp only [TrackPairs.coordinates_index,indexed,bit0]
  by_cases first:a.2=0 <;>by_cases second:c.2=0 <;>by_cases bit:h=0 <;>by_cases address:c.1=slot <;>simp [first,second,bit,address]

set_option maxHeartbeats 2000000 in
theorem input_register (F:Family k) (s:FamilyFile.Selection k) (v u:Fin k→ℕ) (m n:ℤ→Bool):
    (FamilyFile.boot F s v m).register=(FamilyFile.boot F s u n).register:=by
  simp only [FamilyFile.boot,FamilyFile.Home.initial,TrackPairs.media,FamilyFile.Home.source,Sequential.leftState,FamilyFile.media,FamilyFile.Home.frame,FamilyDecision.boot,RecordSource.Physical.Producer.bootConfig,Placement.fill,FamilyDecision.seed,UnaryLoader.input,UnaryLoader.raw]

end Paper7.CircuitBlocks.Boundary.Socket
#print axioms Paper7.CircuitBlocks.Boundary.Socket.initial_bits

