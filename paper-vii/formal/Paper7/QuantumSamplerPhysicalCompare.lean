import Paper7.QuantumSamplerPhysicalEvents
import Paper7.QuantumOneWayReader

/-! Every decision reached on a finite prefix of one ordinary
forward-only stream is reached on the physical feedback machine for
every extension of those very same bits. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages QuantumDyadic QuantumOutputs
def covers (w:ℕ→Bool):ℕ→List Bool→Prop
  | _,[]=>True
  | off,b::bs=>w off=b ∧ covers w (off+1) bs
def Node.trial (z:Node) (seen:List Bool):Live:=⟨z.i,z.pre,z.short,seen⟩
def Node.afterBit (z:Node) (b:Bool):Frame:=⟨z.i,z.pre++[b],by have lt:=z.short;simp;omega⟩
def Node.same (z:Node) (seen:List Bool) (p:Packet):Prop:=p.out=result (decision (z.trial seen)) (z.trial seen)
theorem Node.fresh_same (z:Node):z.same [] (.fresh_ z.toFrame):=by
  change z.toFrame.out=_
  rw [Frame.out,dif_pos (show z.toFrame.pre.length<z.toFrame.i.n from z.short)];rfl
theorem Node.coin_same (z:Node) (s:List Bool) (b:Bool):
    z.same (s++[b]) (.coin (b,z.trial s)):=rfl
theorem decided (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o)
    (run_:FullyRuns D o) (z:Node) (seen:List Bool) (p:Packet) (off:ℕ) (b:Bool)
    (start:Reached D o w root p off) (same:z.same seen p)
    (ch:decision (z.trial seen)=if b then .one else .zero):
    Reached D o w root (.fresh_ (z.afterBit b)) off:=by
  apply reaches_next D o w root p _ off run_ start
  rw [show p.out=_ from same,ch];cases b <;>rfl
theorem awaiting (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o)
    (run_:FullyRuns D o) (z:Node) (seen:List Bool) (p:Packet) (off:ℕ)
    (start:Reached D o w root p off) (same:z.same seen p) (ch:decision (z.trial seen)=.more):
    Reached D o w root (.coin (w off,z.trial seen)) (off+1):=by
  apply reaches_coin D o w root p _ off run_ start
  rw [show p.out=_ from same,ch];rfl
theorem scan {α:Type u} (D:Decider) (o:Fin D.k) (w:ℕ→Bool) (root:PhysicalState D o)
    (run_:FullyRuns D o) (z:Node) (f:Decision→List Bool→α) (holds:α→Prop) (horizon:ℕ)
    (clear:∀(b:Bool) (j:ℕ) (v:List Bool),j+v.length=horizon→covers w j v→Reached D o w root (.fresh_ (z.afterBit b)) j→
      holds (f (if b then .one else .zero) v))
    (short_:holds (f .more [])) (vs seen:List Bool) (off:ℕ) (p:Packet)
    (remaining:off+vs.length=horizon) (bits:covers w off vs) (start:Reached D o w root p off) (same:z.same seen p):
    holds (QuantumOneWay.read (query z.i.gs z.i.x z.pre) (query z.i.gs z.i.x (z.pre++[false])) f
      seen.length (extendIndex 0 seen) vs):=by
  let par:=query z.i.gs z.i.x z.pre;let child:=query z.i.gs z.i.x (z.pre++[false])
  have de (s:List Bool):decision (z.trial s)=cell par child s.length (extendIndex 0 s):=rfl
  change holds (QuantumOneWay.read par child f seen.length (extendIndex 0 seen) vs)
  induction vs generalizing seen off p with
  | nil=>
    rw [QuantumOneWay.read];cases h:cell par child seen.length (extendIndex 0 seen) with
    | zero=>exact clear false off [] remaining trivial (decided D o w root run_ z seen p off false start same ((de seen).trans h))
    | one=>exact clear true off [] remaining trivial (decided D o w root run_ z seen p off true start same ((de seen).trans h))
    | more=>exact short_
  | cons b vs ih=>
    rw [QuantumOneWay.read];cases h:cell par child seen.length (extendIndex 0 seen) with
    | zero=>exact clear false off (b::vs) remaining bits (decided D o w root run_ z seen p off false start same ((de seen).trans h))
    | one=>exact clear true off (b::vs) remaining bits (decided D o w root run_ z seen p off true start same ((de seen).trans h))
    | more=>
      have step:=awaiting D o w root run_ z seen p off start same ((de seen).trans h)
      rw [bits.1] at step
      have continued:=ih (seen++[b]) (off+1) (.coin (b,z.trial seen)) (by simp at remaining; omega) bits.2 step (z.coin_same seen b)
      simpa only [List.length_append,List.length_singleton,ordinal] using continued
#print axioms scan
end Paper7.QuantumSamplingBranch
end
