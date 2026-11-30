import Paper7.OrdinaryMenuOracleHeader
import Paper7.OrdinaryMenuOracleInvocation
import Paper7.OrdinaryMenuOraclePlacement
import Paper7.OrdinaryMenuQueryCallback
import Paper7.NativeDfsExternalCycle

/-! One finite physical table dispatches the ordinary fixed-origin
work program, state exchange, and high-digit query. All three run
on the same named input and answer tapes. -/
namespace Paper7.OrdinaryMenuPublic.OracleHost
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation Relativized
open NativeDfsControl NativeDfsControl.Exchange Scratch.Map
open OracleHeader
abbrev binary (D:ReductionLanguages.Decider) (o:Fin D.k):=FixedOrigin.binary D o
def bit (p:Phase):Fin 19:=p.castAdd 3
@[simp] theorem mode (p j:Phase) (v:Flags):(pose p v) (bit j)=decide (j=p):=by
  simp [pose,FiniteControl.registers,bit]
def primary (k:ℕ):=Placement.machine (ports k) (.refl 2) OracleHeader.table
def start_ (k:ℕ) (p:Phase) (v:Flags) (x y:Word):=large k (OracleHeader.frame (origin p v) x y)
theorem register (k:ℕ) (p:Phase) (v:Flags) (x y:Word):(start_ k p v x y).register=pose p v:=by
  simp only [start_,large,Placement.fill,OracleHeader.frame,FiniteControl.placed,OracleHeader.wordState,origin,pose]
theorem heads (k:ℕ) (p:Phase) (v:Flags) (x y:Word):(start_ k p v x y).head=fun _=>0:=by
  change (large k (Exchange.state Exchange.start 0 (atHome x y))).head=_
  exact large_head k Exchange.start x y
theorem tapes (k:ℕ) (p:Phase) (v:Flags) (x y:Word):(start_ k p v x y).tape=filePair x y:=by
  change (large k (Exchange.state Exchange.start 0 (atHome x y))).tape=_
  exact large_tape k Exchange.start x y
theorem checked (k:ℕ) (u v b:Bool) (w y:Word):
    let x:=record (u::v::b::w)
    run (primary k) (start_ k 0 blank x y) 10=start_ k (operation (u,v,b)) (u,v,b) x y:=
  (Placement.run_fill (ports k) (.refl 2) OracleHeader.table (quiet k 19) _ 10).trans
    (congrArg (large k) (OracleHeader.checked u v b w y))
theorem stop (k:ℕ) (p:Phase) (v:Flags) (x y:Word) (lo:10≤p.val):
    (primary k).table[code (read (start_ k p v x y))]=none:=by
  rw [primary,Placement.fetched,show Placement.restrict (ports k) (.refl 2) (start_ k p v x y)=
    OracleHeader.frame (origin p v) x y from Placement.restrict_fill ..,OracleHeader.stopped p v x y lo,Option.map_none]

variable (D:ReductionLanguages.Decider) (o:Fin D.k)
abbrev q₁:=(binary D o).q
def first:Subroutine.Interface 19 (q₁ D o) where
  calling a:=a (bit localCall)||a (bit queryCall)
  calleeControl _ :=(binary D o).control
  resume a _:=pose (if a (bit localCall) then exchangeCall else submitCall) blank
def plain:=Subroutine.machine (first D o) (primary D.k) (binary D o).machine
def second:Subroutine.Interface (19+q₁ D o+1) 7 where
  calling a:=a (Sequential.leftRef (bit exchangeCall))
  calleeControl _:=Exchange.Controller.pc Exchange.stamp
  resume _ _:=Sequential.registers false (pose 0 blank) (fun _=>false)
def caller:=Subroutine.machine (second D o) (plain D o) (Exchange.Controller.host D.k)
def callee (k:ℕ):Relativized.Machine 11 (size_ k):=
  Placed.machine (ports k) QueryReturn.device (by change (1:ℕ)≠0;decide)
def last_:Subroutine.Interface (19+q₁ D o+1+7+1) 11 where
  calling a:=a (Sequential.leftRef (Sequential.leftRef (bit submitCall)))
  calleeControl _:=QueryReturn.device.control
  resume _ _:=Sequential.registers false (Sequential.registers false (pose 0 blank) (fun _=>false)) (fun _=>false)
def header:=Sequential.registers false (Sequential.registers false (pose 0 blank) (fun _:Fin (q₁ D o)=>false)) (fun _:Fin 7=>false)
def device:=Returning.machine (last_ D o) (caller D o) (header D o)
  (Sequential.leftRef (Sequential.leftRef (bit accept))) (callee D.k)
def site (left:Fin (q₁ D o)→Bool) (right:Fin 7→Bool) (oracle:Fin 11→Bool)
    (p:Phase) (v:Flags) (x y:Word) :=
  Sequential.leftState oracle (Sequential.leftState right (Sequential.leftState left (start_ D.k p v x y)))
theorem initial (x:Word):(device D o).initial (Fields.word x)=
    site D o (fun _=>false) (fun _=>false) (fun _=>false) 0 blank x []:=by
  apply Config.mk.injEq .. |>.mpr
  refine ⟨rfl,?_,?_⟩
  · exact (heads D.k 0 blank x []).symm
  · funext i z b
    change _=(start_ D.k 0 blank x []).tape i z b
    rw [tapes,Controller.uploaded]
    let m:=device D o
    let local_:ReductionLanguages.Decider:=⟨_,_,erase m,m.control,m.accept⟩
    exact source_cells local_ (Fields.word x) i z b
end Paper7.OrdinaryMenuPublic.OracleHost
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.device
#print axioms Paper7.OrdinaryMenuPublic.OracleHost.initial
