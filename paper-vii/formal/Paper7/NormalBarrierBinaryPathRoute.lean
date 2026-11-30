import Paper7.NormalBarrierBinaryPathRootCells
/-! Decode the physical vertex class by the intervals of combined
binary numbers, then run its one fixed ordinary entry program. No class
tag or augmented local data is part of the historical source. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath.Historical
open NativeDfsControl NativeDfsControl.Files NativeValueOracle Geometry NativePorts WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes
def beginTap (x:Experiment):=x.a.graph.V+x.a.graph.H
def beginBlock (x:Experiment):=beginTap x+x.a.width
def beginStart (x:Experiment):=beginBlock x+Blocks x.a
def beginEnd (x:Experiment):=beginStart x+1
def beginCol (x:Experiment):=beginEnd x+1
def limit (x:Experiment):=beginCol x+Links x.a
abbrev CountF (f:Experiment→ℕ):=Num Visit.raw (fun v=>f v.x)
theorem firstTap:CountF beginTap:=descriptor.first.then_ (oldRows.reindex (fun v:Visit=>v.x.job))
theorem firstBlock:CountF beginBlock:=firstTap.tallyAdd (descriptor.first.then_ (marks.reindex (fun v:Visit=>v.x.job)))
theorem firstStart:CountF beginStart:=firstBlock.tallyAdd (descriptor.first.then_ (blocks.reindex (fun v:Visit=>v.x.job)))
theorem firstEnd:CountF beginEnd:=firstStart.successor
theorem firstCol:CountF beginCol:=firstEnd.successor
structure Band {A:Type} (f:A→Visit) (lo hi:Experiment→ℕ):Prop where
  file:Printed f
  inside:∀a,lo (f a).x≤(f a).i.val ∧ (f a).i.val<hi (f a).x
def merged {A B:Type} (l:A→Visit) (r:B→Visit):A⊕B→Visit:=Sum.elim l r
theorem Band.join {A B:Type} {l:A→Visit} {r:B→Visit} {lo mid hi:Experiment→ℕ}
    (left:Band l lo mid) (right:Band r mid hi) (cut:CountF mid)
    (mon:∀x,lo x≤mid x ∧ mid x≤hi x):Band (merged l r) lo hi:=by
  let use_:=merged l r
  let flag:=fun a:A⊕B=>decide (mid (use_ a).x≤(use_ a).i.val)
  have actual:Prints (Visit.raw ∘ use_) (fun a=>[flag a]):=(ChoiceGrid.compare cut idNum).reindex use_
  have cover (a:A⊕B):(∃z,a=Sum.inl z ∧ flag a=false)∨∃z,a=Sum.inr z ∧ flag a=true:=by
    cases a with
    | inl z=>exact .inl ⟨z,rfl,decide_eq_false (Nat.not_le.mpr (left.inside z).2)⟩
    | inr z=>exact .inr ⟨z,rfl,decide_eq_true (right.inside z).1⟩
  refine ⟨partition _ _ flag actual Sum.inl Sum.inr left.file right.file cover,?_⟩
  intro a;cases a with
  | inl z=>exact ⟨(left.inside z).1,(left.inside z).2.trans_le (mon (l z).x).2⟩
  | inr z=>exact ⟨(mon (r z).x).1.trans (right.inside z).1,(right.inside z).2⟩
abbrev TapVisit:=Left.visit ∘ tapRow
abbrev BlockVisit:=Left.visit ∘ blockRow
abbrev StartVisit:=Left.visit ∘ endRow false
abbrev EndVisit:=Left.visit ∘ endRow true
abbrev ColVisit:=Right.visit ∘ colRow
theorem taps:Band TapVisit beginTap beginBlock:=by
  refine ⟨tapFile,fun p=>?_⟩
  change beginTap p.x≤beginTap p.x+p.i.val ∧ beginTap p.x+p.i.val<beginTap p.x+p.x.a.width
  have:=p.i.isLt;omega
theorem blocks_:Band BlockVisit beginBlock beginStart:=by
  refine ⟨blockFile,fun p=>?_⟩
  change beginTap p.x+p.x.a.width≤beginTap p.x+(p.x.a.width+p.j.val) ∧
    beginTap p.x+(p.x.a.width+p.j.val)<beginTap p.x+p.x.a.width+Blocks p.x.a
  have:=p.j.isLt;omega
theorem start_:Band StartVisit beginStart beginEnd:=by
  refine ⟨startFile,fun p=>?_⟩
  change beginTap p.x+p.x.a.width+Blocks p.x.a≤beginTap p.x+(p.x.a.width+(Blocks p.x.a+0)) ∧
    beginTap p.x+(p.x.a.width+(Blocks p.x.a+0))<beginTap p.x+p.x.a.width+Blocks p.x.a+1
  omega
theorem end_:Band EndVisit beginEnd beginCol:=by
  refine ⟨finishFile,fun p=>?_⟩
  change beginTap p.x+p.x.a.width+Blocks p.x.a+1≤beginTap p.x+(p.x.a.width+(Blocks p.x.a+1)) ∧
    beginTap p.x+(p.x.a.width+(Blocks p.x.a+1))<beginTap p.x+p.x.a.width+Blocks p.x.a+1+1
  omega
theorem cols:Band ColVisit beginCol limit:=by
  refine ⟨colFile,fun p=>?_⟩
  have shape:Vertices p.x.a=beginCol p.x:=by unfold Vertices beginCol beginEnd beginStart beginBlock beginTap;omega
  change beginCol p.x≤Vertices p.x.a+(wire p.x.a p.e).val ∧ Vertices p.x.a+(wire p.x.a p.e).val<beginCol p.x+Links p.x.a
  rw [shape];have:=(wire p.x.a p.e).isLt;omega
abbrev AddedVisits:=CopyAt⊕(GatePorts.Query⊕(Boundary⊕(Boundary⊕Column)))
def asAdded:AddedVisits→Visit:=merged TapVisit (merged BlockVisit (merged StartVisit (merged EndVisit ColVisit)))
theorem added:Band asAdded beginTap limit:=by
  have ec:=end_.join cols firstCol (by intro x;simp only [limit,beginCol];omega)
  have se:=start_.join ec firstEnd (by intro x;simp only [limit,beginCol,beginEnd];omega)
  have be:=blocks_.join se firstStart (by intro x;simp only [limit,beginCol,beginEnd,beginStart];omega)
  exact taps.join be firstBlock (by intro x;simp only [limit,beginCol,beginEnd,beginStart,beginBlock];omega)
end Paper7.NormalBarrier.BinaryPath.Historical
#print axioms Paper7.NormalBarrier.BinaryPath.Historical.added
