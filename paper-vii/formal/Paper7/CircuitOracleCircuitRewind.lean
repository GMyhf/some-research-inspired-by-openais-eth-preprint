import Paper7.CircuitOracleWidthReaderMeasure

/-! Return a binary source head from any position up to its right
boundary without assuming its distance is already stored in a counter. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
open WordSimulation.MultiTape
def motion {r : ℕ} (i : Fin 3) (m : Move):Edit r 3:=⟨i,m,fun _=>.stay,none⟩
def leftward : Code r 3:=⟨0,2,fun pc s=>
  if pc=0 then .move (motion 1 .left) else if pc=1 then
    if s.present then .move (motion 1 .left) else .move (motion 2 .right) else .stop⟩
def located (d : Data r) (p : ℤ) (i : Fin 3):=({d with cursor:=p}).atPC i

theorem first (d : Data r) (x : ReductionLanguages.Input) (A : Word→Bool):
    tick leftward x A (d.atPC 0)=located d (d.cursor-1) 1:=by
  simp [tick,leftward,motion,located,Data.atPC,edit,Move.int,Move.code,Move.nat,displacement,emit];omega
theorem shift (d : Data r) (x : ReductionLanguages.Input) (A : Word→Bool) (j : ℕ) (in_ : j<x.1):
    tick leftward x A (located d j 1)=located d ((j:ℤ)-1) 1:=by
  have occupied:RawWriter.sourceCell x (j:ℤ) 1=true:=(at_cell x j in_).2
  simp [tick,leftward,motion,located,Data.atPC,edit,snapshot,occupied,Move.int,Move.code,Move.nat,displacement,emit];omega
theorem home (d : Data r) (x : ReductionLanguages.Input) (A : Word→Bool):
    tick leftward x A (located d (-1) 1)=located d 0 2:=by
  have absent:RawWriter.sourceCell x (-1) 1=false:=by simp [RawWriter.sourceCell]
  simp [tick,leftward,motion,located,Data.atPC,edit,snapshot,absent,Move.int,Move.code,Move.nat,displacement,emit]

theorem returned (d : Data r) (x : ReductionLanguages.Input) (A : Word→Bool) (p : ℕ)
    (pos:d.cursor=(p:ℤ)) (bound:p≤x.1):
    Runs (.ofCode leftward) x A d {d with cursor:=0} (p+2):=by
  have travel (j : ℕ) (le:j≤p):steps leftward x A (d.atPC 0) (1+j)=located d ((p:ℤ)-1-j) 1:=by
    induction j with
    | zero=>simpa only [Nat.add_zero,Nat.cast_zero,sub_zero,pos,steps] using first d x A
    | succ j ih=>
      rw [show 1+(j+1)=(1+j)+1 by omega,steps,ih (by omega)]
      have index:((p-1-j:ℕ):ℤ)=(p:ℤ)-1-j:=by omega
      rw [←index,shift d x A (p-1-j) (by omega)]
      congr 1;omega
  refine ⟨(2:Fin 3),p+2,le_rfl,?_,rfl⟩
  change steps leftward x A (d.atPC 0) (p+2)=located d 0 2
  rw [show p+2=(1+p)+1 by omega,steps,travel p le_rfl,show (p:ℤ)-1-p=(-1) by omega,home]
end Paper7.CircuitLanguages.Relativized.Counter.CircuitScan
#print axioms Paper7.CircuitLanguages.Relativized.Counter.CircuitScan.returned

