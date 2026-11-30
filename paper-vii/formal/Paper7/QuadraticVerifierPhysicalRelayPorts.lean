import Paper7.QuadraticVerifierPhysicalRelayBoot

namespace Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem links (a : ℕ) (i : Fin (budget a+2)):(buffer a).lookup ((target a).slot i)=
    if i.val=0 then some 1 else if i.val=1 then some 2 else if i.val=budget a+1 then some 3 else none:=by
  by_cases h0:i.val=0
  · rw [if_pos h0]
    have eq:(target a).slot i=(buffer a).slot 1:=Fin.ext h0
    rw [eq,(buffer a).lookup_slot]
  by_cases h1:i.val=1
  · rw [if_neg h0,if_pos h1]
    have eq:(target a).slot i=(buffer a).slot 2:=Fin.ext h1
    rw [eq,(buffer a).lookup_slot]
  by_cases hr:i.val=budget a+1
  · rw [if_neg h0,if_neg h1,if_pos hr]
    have eq:(target a).slot i=(buffer a).slot 3:=Fin.ext hr
    rw [eq,(buffer a).lookup_slot]
  rw [if_neg h0,if_neg h1,if_neg hr]
  cases hit:(buffer a).lookup ((target a).slot i) with
  | none=>rfl
  | some t=>
    have eq:=congrArg Fin.val ((buffer a).slot_lookup _ t hit);have fit:=i.isLt
    change (wires a t).val=i.val at eq
    fin_cases t <;>simp [wires] at eq <;>omega

def ctrl (F : Family 2):=(Walsh.Replay.boot (F.input (fun _=>0)) (fun _=>false)).register
def hosted (a : ℕ) (C : Config q 4 8):=Placement.fill (buffer a) tracks blank C
def requested (xs : List Event):=parameters (inputs xs) (rank xs)
def destination (F : Family 2) (xs : List Event):=Walsh.Replay.boot (F.input (requested xs)) (NativeBinary.memory (payload xs))
def deposited (F : Family 2) (xs : List Event):=Sequential.transfer (ctrl F) (hosted F.recordPrinter.scratch (frame xs (end_ xs)))

theorem loaded (F : Family 2) (xs : List Event):
    Placement.restrict (target F.recordPrinter.scratch) tracks (deposited F xs)=destination F xs:=by
  let a:=F.recordPrinter.scratch
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · funext i
    change (deposited F xs).head ((target a).slot i)=(destination F xs).head i
    rw [show (destination F xs).head i=0 from replay_home ..]
    change ((buffer a).lookup ((target a).slot i)).elim 0 (frame xs (end_ xs)).head=0
    rw [links];split_ifs <;>rfl
  · funext i z h
    change (deposited F xs).tape ((target a).slot i) z (tracks.slot h)=(destination F xs).tape i z h
    rw [show (destination F xs).tape i z h=initialCell a (requested xs) (NativeBinary.memory (payload xs)) i z h from replay_bits ..]
    simp only [deposited,Sequential.transfer,hosted,Placement.fill,blank,tracks.lookup_slot]
    rw [links]
    have cases_ : i.val=0 ∨ i.val=1 ∨ 2 ≤ i.val:=by omega
    rcases cases_ with h0|h1|rest
    · have lo:i.val<2:=by omega
      rw [if_pos h0];change medium (end_ xs) 0 z h=_
      simp only [initialCell,dif_pos lo,medium,channel,end_,returning,port0]
      have vi:(⟨i.val,lo⟩:Fin 2)=0:=Fin.ext h0
      simp [vi,requested,parameters]
    · have lo:i.val<2:=by omega
      rw [if_neg (by omega),if_pos h1];change medium (end_ xs) 1 z h=_
      simp only [initialCell,dif_pos lo,medium,channel,end_,returning,port1]
      have vi:(⟨i.val,lo⟩:Fin 2)=1:=Fin.ext h1
      simp [vi,requested,parameters]
    · have lo:¬i.val<2:=by omega
      rw [if_neg (by omega),if_neg (by omega)]
      by_cases ram:i.val=budget a+1
      · rw [if_pos ram];change medium (end_ xs) 2 z h=_
        rw [initialCell,dif_neg lo,if_pos (show i.val=2+a+1 from ram)]
        simp [medium,channel,end_,returning,port2]
      · rw [if_neg ram];change false=initialCell a _ _ i z h
        rw [initialCell,dif_neg lo,if_neg (show i.val≠2+a+1 from ram)]

end Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader
#print axioms Paper7.QuadraticVerifier.RankReduction.Physical.Relay.Loader.loaded

