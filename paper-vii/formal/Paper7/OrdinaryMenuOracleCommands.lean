import Paper7.OrdinaryMenuOracleEnabled
import Paper7.NativeValueSpaceTransition

/-! The caller's actual finite table and current local tape cells decide
whether its next transition is an oracle ask. The unused answer bit is
zero on both ordinary and halt transitions. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.OraclePost
open NativeDfsControl NativeDfsControl.Files NativeValueOracle CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape Relativized SpaceWindow
def readsOracle (M:Relativized.Machine q k) (key:Query q k 2→Bool):Bool:=
  match M.table[code key] with
  | .ask _ _=>true
  | _=>false
theorem reads_file (M:Relativized.Machine q k):Prints Window.file (fun w=>[readsOracle M w.key]):=by
  let e:=queryCode q k 2
  let x:=fun (w:Window q k) (i:Fin (q+k*2))=>w.key (e.symm i)
  have each_ (i:Fin (q+k*2)):Prints Window.file (fun w=>[x w i]):=observed (e.symm i)
  apply (SpaceWindow.boolean (q+k*2) x each_ (fun v=>readsOracle M (v∘e))).congr
  intro w
  change [readsOracle M (fun i=>w.key (e.symm (e i)))]=_
  simp only [Equiv.symm_apply_apply]
theorem unused (M:Relativized.Machine q k) (w:Window q k) (b:Bool):
    SpaceWindow.advance M ((if readsOracle M w.key then b else false),w)=SpaceWindow.advance M (b,w):=by
  have pick:action M ((if readsOracle M w.key then b else false),w)=action M (b,w):=by
    cases eq_:M.table[code w.key] <;>simp [action,chosen,readsOracle,eq_]
  unfold SpaceWindow.advance
  rw [pick]
end Paper7.OrdinaryMenuPublic.OraclePost
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.reads_file
#print axioms Paper7.OrdinaryMenuPublic.OraclePost.unused
