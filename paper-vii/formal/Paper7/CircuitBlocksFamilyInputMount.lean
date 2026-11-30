import Paper7.CircuitBlocksFamilyInputSocket
import Paper7.CircuitBlocksLocalExtractSpace

namespace Paper7.CircuitBlocks.Boundary.Socket
open WordSimulation.MultiTape CounterCode.Stmt.Emitter RecordSource Placement.Shared
open CircuitLanguages CircuitLanguages.Preparation QuadraticVerifier.RankReduction.Physical
open Relay.Chain

def lanes (F:Family n) (s:FamilyFile.Selection n):= ((n+(FamilyFile.text F s).scratch+5)*4)*2
def plug (F:Family n) (s:FamilyFile.Selection n) (o:Fin k):=sender (onePort o) (onePort (dataLane F s))
def line (h:Fin B):=sender (onePort h) (onePort (0:Fin 2))
def ctl (F:Family n) (s:FamilyFile.Selection n):=(FamilyFile.boot F s (fun _=>0) (fun _=>false)).register

def background (q k B:ℕ) (F:Family n) (s:FamilyFile.Selection n) (v:Fin n→ℕ):Config q (lanes F s+k) (2+B):=
  Placement.fill (receiver (lanes F s) k) (receiver 2 B) Relay.Loader.blank
    (Sequential.transfer (fun _:Fin q=>false) (FamilyFile.boot F s v (fun _=>false)))

def mount (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (v:Fin n→ℕ) (C:Config q k B):=
  Placement.fill (plug F s o) (line h) (background q k B F s v) C

def entered (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (v:Fin n→ℕ) (C:Config q k B):=
  Sequential.transfer (ctl F s) (mount F s o h v C)

theorem base_heads (q k B:ℕ) (F:Family n) (s:FamilyFile.Selection n) (v:Fin n→ℕ) (i):
    (background q k B F s v).head i=0:=by
  change ((receiver (lanes F s) k).lookup i).elim 0 (FamilyFile.boot F s v (fun _=>false)).head=0
  cases (receiver (lanes F s) k).lookup i with
  | none=>rfl
  | some j=>exact Relay.printer_home F s v _ j

theorem mounted_heads (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (v:Fin n→ℕ) (C:Config q k B)
    (home:∀i,C.head i=0) (i):(mount F s o h v C).head i=0:=by
  change ((plug F s o).lookup i).elim ((background q k B F s v).head i) C.head=0
  rw [base_heads];cases (plug F s o).lookup i <;>simp [home]

theorem received (F:Family n) (s:FamilyFile.Selection n) (o:Fin k) (h:Fin B) (v:Fin n→ℕ) (C:Config q k B) (m:ℤ→Bool)
    (at0:C.head o=0) (bytes:∀z,C.tape o z h=m z):
    Placement.restrict (receiver (lanes F s) k) (receiver 2 B) (entered F s o h v C)=FamilyFile.boot F s v m:=by
  let P:=onePort o;let Q:=onePort (dataLane F s);let U:=onePort h;let V:=onePort (0:Fin 2)
  let R:=receiver (lanes F s) k;let G:=receiver 2 B;let back:=background q k B F s v
  let S:=Placement.Shared.view P Q U V (ctl F s) back C
  have bg:Placement.restrict R G back=Sequential.transfer (fun _:Fin q=>false) (FamilyFile.boot F s v (fun _=>false)):=Placement.restrict_fill .. 
  change S=FamilyFile.boot F s v m
  apply Config.mk.injEq .. |>.mpr;refine ⟨rfl,?_,?_⟩
  · funext j;change S.head j=(FamilyFile.boot F s v m).head j
    rw [show (FamilyFile.boot F s v m).head j=0 from Relay.printer_home ..]
    have r:=Placement.Shared.head P Q U V (ctl F s) back C j
    change S.head j=_ at r
    rw [r,base_heads];by_cases port:j=dataLane F s <;>simp [P,Q,onePort,port,at0]
  · funext i z b;change S.tape i z b=(FamilyFile.boot F s v m).tape i z b
    have row:=Placement.Shared.cell P Q U V (ctl F s) back C i z b
    change S.tape i z b=_ at row
    have old:back.tape (R.slot i) z (G.slot b)=(FamilyFile.boot F s v (fun _=>false)).tape i z b:=congrArg (fun t=>t.tape i z b) bg
    rw [row,initial_bits]
    dsimp only [R,G,lanes] at old
    simp only [old]
    by_cases ip:i=dataLane F s <;>by_cases bp:b=0 <;>simp [P,Q,U,V,onePort,ip,bp,bytes]

end Paper7.CircuitBlocks.Boundary.Socket
#print axioms Paper7.CircuitBlocks.Boundary.Socket.received

