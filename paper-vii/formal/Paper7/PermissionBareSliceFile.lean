import Paper7.PermissionBareLayoutWindow
import Paper7.NativeMeasuredSliceFields

/-! A computed geometry can choose the length as well as the start of
its binary return. The ordinary machine exports just those real bytes,
even when all of their payload bits are zero. -/
namespace Paper7.PermissionBareSliceFile
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Flat Interpreter
open DefinitionalCNF PermissionIndexedFile PermissionBareLayoutContinuation
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def liftLen (T:Term 1):Term 7:=Family.Window.term (fun _=>.var 2) T
def bound (src n:Term 7):Term 1:=(PermissionBareLayoutFile.budget (src.plus n)).plus (.constant 1)
def count (n:Term 7):Term 1:=PermissionBareLayoutFile.budget n
def keep (s n:Term 7):Term 1:=(bound s n).plus ((count n).plus (count n))
def phase (P:Family 7) (s n:Term 7):Family 7:=
  .seq P (NativeMeasuredSlice.emit s n (liftLen (count n)) (liftLen (bound s n)))
def bare (P:Family 7) (s n:Term 7):Family 1:=PermissionBareHeader.program
  (program (phase P s n) (PermissionBareLayoutFile.take_ (keep s n))) PermissionBareHeader.lengthTerm (keep s n)

theorem lifted {n:ℕ} (F:CNF (Fin n)) (T:Term 1):
    (liftLen T).eval (env F)=T.eval (fun _=>(write F).length):=by
  rw [liftLen,Family.Window.term_value];rfl

theorem raw {n:ℕ} (F:CNF (Fin n)) (small:n≤(write F).length) (P:Family 7) (s t:Term 7):
    let v₁:Fin 1→ℕ:=fun _=>(write F).length;let v:=env F;let m:=memory (write F)
    agree ((keep s t).eval v₁) (rows 0 m ((bare P s t).rows v₁))
      (rows 0 (PermissionBareLayoutFile.bank F) ((phase P s t).rows v)):=by
  let L:=(write F).length;let v₁:Fin 1→ℕ:=fun _=>L;let K:=keep s t;let A:=phase P s t
  let K₄:=PermissionBareLayoutFile.take_ K;let m:=memory (write F)
  have t₄:K₄.eval (PermissionExposedAutomaticLayout.dim F)=K.eval v₁:=by
    change (Family.Window.term (fun _=>PermissionExposedSourceFlags.L) K).eval _=_
    rw [Family.Window.term_value];rfl
  have first_:=PermissionBareHeader.from_bytes F (program A K₄) PermissionBareHeader.lengthTerm K v₁ rfl small
    (PermissionBareHeader.limits F).2
  have second:=evaluated F A K₄ m
  dsimp only;intro j hj;exact (first_ j hj).trans (second j (hj.trans_eq t₄.symm))

end Paper7.PermissionBareSliceFile
#print axioms Paper7.PermissionBareSliceFile.raw
