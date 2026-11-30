import Paper7.AlgebraPermissionExposedShiftMachine
import Paper7.NativeBinaryMemory
import Paper7.NativeBinaryBitwise

/-! The single row file handles any destination width and any old
memory. All original fields stay below its write frontier so a
preceding parser supplies the actual flags on the same memory. -/
namespace Paper7.PermissionExposedShiftRun
open PermissionExposedCountShift PermissionExposedShiftMachine NativeBinary
  WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter

def grid (n w b:Term d):Cuboid.Grid d:=⟨b,n.plus (.constant 1),.constant 1,w⟩
def endT (n w b:Term d):=b.plus ((n.plus (.constant 1)).times w)
def emit (n w a f eb b:Term d):Family d:=
  (Cuboid.table (grid n w b) (formula a.up.up.up f.up.up.up eb.up.up.up b.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d))).compile (endT n w b)

theorem computed (n w a f eb b:Term d) (v:Fin d→ℕ) (m:ℤ→Bool) (x:ℕ) (bad:Bool) (flags:ℕ→Bool)
    (init:a.eval v+w.eval v≤b.eval v) (fr:f.eval v+n.eval v≤b.eval v) (er:eb.eval v<b.eval v)
    (input:∀j<w.eval v,m (a.eval v+j:ℕ)=x.testBit j) (readBit:m (eb.eval v)=bad)
    (readFlags:∀i<n.eval v,m (f.eval v+i:ℕ)=flags i):
    let out:=rows 0 m ((emit n w a f eb b).rows v)
    agree (b.eval v) out m ∧ view out (b.eval v+n.eval v*w.eval v) (w.eval v)=
      BitStream.low (w.eval v) (value x bad flags (n.eval v)) []:=by
  let g:=grid n w b
  let body:=formula a.up.up.up f.up.up.up eb.up.up.up b.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d)
  let refm:=reference m (b.eval v) (w.eval v) x bad flags
  have cap:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)≤(endT n w b).eval v:=by
    simp only [g,grid,endT,Term.times_value,Term.plus,Term.eval,Bin.eval,Nat.one_mul,le_refl]
  have seed:agree (g.base.eval v) m refm:=Cuboid.view_before m _ _ _ _
  have whole:=Cuboid.memory g body v (endT n w b) m refm cap seed (by
    intro i hi h hh j hj
    have ind:i≤n.eval v:=by change i<n.eval v+1 at hi;omega
    have hole:h=0:=by change h<1 at hh;omega
    subst h
    let v':=Cuboid.env v i 0 j
    obtain ⟨ti,_,co⟩:=Cuboid.selections v i 0 j
    have aq:=Cuboid.raised a v i 0 j;have fq:=Cuboid.raised f v i 0 j;have eq:=Cuboid.raised eb v i 0 j
    have bq:=Cuboid.raised b v i 0 j;have wq:=Cuboid.raised w v i 0 j
    have ch:=checked a.up.up.up f.up.up.up eb.up.up.up b.up.up.up w.up.up.up (Cuboid.tick d) (Cuboid.column d) v' m x bad flags
      (n:=n.eval v) (by rw [ti];exact ind) (by rw [co,wq];exact hj) (by rwa [aq,wq,bq]) (by rwa [fq,bq])
      (by rwa [eq,bq]) (by rw [wq,aq];exact input) (by rwa [eq]) (by rw [fq];exact readFlags)
    simp only [v',bq,wq,ti,co] at ch
    refine ⟨ch.1,ch.2.trans (at_ m _ _ x bad flags i j hj).symm⟩)
  have end_:g.base.eval v+g.times.eval v*(g.levels.eval v*g.width.eval v)=b.eval v+(n.eval v+1)*w.eval v:=by
    simp only [g,grid,Term.plus,Term.eval,Bin.eval,Nat.one_mul]
  rw [end_] at whole
  constructor
  · intro i hi;exact (whole i (hi.trans_le (Nat.le_add_right ..))).trans (seed i hi).symm
  · apply (low_at ..).mpr;intro j
    have addr:spot (b.eval v) (w.eval v) (n.eval v) j.val=b.eval v+n.eval v*w.eval v+j.val:=by
      simp only [spot,Cuboid.index,Nat.one_mul,Nat.zero_mul,Nat.add_zero]
    have access:=Cuboid.inside (b.eval v) (n.eval v+1) 1 (w.eval v) (n.eval v) 0 j.val (by omega) (by decide) j.isLt
    rw [Nat.one_mul] at access
    rw [←addr]
    exact (whole _ access).trans (at_ m _ _ x bad flags _ _ j.isLt)

#print axioms computed
end Paper7.PermissionExposedShiftRun
