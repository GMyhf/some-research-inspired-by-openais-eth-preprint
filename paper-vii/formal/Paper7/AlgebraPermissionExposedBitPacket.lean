import Paper7.AlgebraPermissionExposedBitSlots
import Paper7.AlgebraPermissionExposedTwoHeaders

/-! A self-delimiting bit-query packet exposes both the genuine host
record length and the actual common index-field width to a downstream
reader. Both headers come from the same run that built the records. -/
set_option maxRecDepth 8192
namespace Paper7.PermissionExposedBitPacket
open DefinitionalCNF CNFCloning PermissionExposedGeometry PermissionBareHeader PermissionBareLayoutContinuation
  NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat
open scoped Classical

def start (p P dt:ℕ):Term 7:=(PermissionExposedNativeHost.start.plus (PermissionExposedBitSlots.lengthT p P dt)).plus (.constant 1)
def length_ (p P dt:ℕ):Term 7:=(PermissionExposedTwoHeaders.headLen PermissionExposedNativeHost.length_ (PermissionExposedBitSlots.widthT p P dt)).plus (PermissionExposedBitSlots.lengthT p P dt)
def program (p P dt:ℕ):Family 7:=.seq (PermissionExposedBitSlots.program p P dt)
  (PermissionExposedTwoHeaders.program PermissionExposedNativeHost.start (PermissionExposedBitSlots.lengthT p P dt)
    PermissionExposedNativeHost.length_ (PermissionExposedBitSlots.widthT p P dt) (start p P dt))

def frame (host:List Bool) (w:ℕ) (menu:List Bool):=(delimiter host.length++delimiter w)++(host++menu)
variable {n:ℕ} (G:CNF (Fin n)) (small:∀x,Fintype.card (Fiber G x)≤3) (three:∀c∈G,c.length≤3)
noncomputable def packet (p P dt:ℕ):=frame (PermissionExposedNativeHost.record G small three)
  ((PermissionExposedBitSlots.widthT p P dt).eval (env G)) (PermissionExposedBitSlots.menu G p P dt)

theorem computed (p P dt:ℕ):
    let v:=env G
    view (rows 0 (PermissionBareLayoutFile.bank G) ((program p P dt).rows v)) ((start p P dt).eval v) ((length_ p P dt).eval v)=
      packet G small three p P dt:=by
  let v:=env G;let m:=PermissionBareLayoutFile.bank G;let curr:=rows 0 m ((PermissionExposedBitSlots.program p P dt).rows v)
  let h:=PermissionExposedNativeHost.record G small three;let menu:=PermissionExposedBitSlots.menu G p P dt;let xs:=h++menu
  let size:=(PermissionExposedBitSlots.lengthT p P dt).eval v;let a:=PermissionExposedNativeHost.start.eval v
  have full:=PermissionExposedBitSlots.computed G small three p P dt;dsimp only at full
  have hs:=congrArg List.length (PermissionExposedNativeHost.computed G small three)
  rw [view_length] at hs
  have l:=congrArg List.length full;rw [view_length] at l
  have size_:size=xs.length:=l
  have input:view curr a xs.length=xs:=size_ ▸ full
  have printed:=PermissionExposedTwoHeaders.written PermissionExposedNativeHost.start (PermissionExposedBitSlots.lengthT p P dt)
    PermissionExposedNativeHost.length_ (PermissionExposedBitSlots.widthT p P dt) (start p P dt) v curr xs size_ input
    (by change a+xs.length≤a+size+1;omega)
  dsimp only;rw [program,Family.rows,rows_append]
  change view _ _ ((PermissionExposedTwoHeaders.headLen _ _).eval v+size)=_
  rw [size_];exact printed.trans (by rw [hs];rfl)

#print axioms computed
end Paper7.PermissionExposedBitPacket
