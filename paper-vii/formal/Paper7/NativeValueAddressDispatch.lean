import Paper7.NativeValueLeafSubsetReadout
import Paper7.NativeValueModePrefix
import Paper7.NativeValueProbeDirectInterpolation
import Paper7.NativeValueCNFRootReduction

/-! A finite tag dispatch on genuine source and output words. Both the
tag constructor and its run-time selection are ordinary polynomial-bit
machines; the tags are public and independent of the numerical values. -/
noncomputable section
namespace Paper7.NativeValueOracle.Addresses
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsLeaf
open CircuitLanguages CircuitLanguages.Preparation CountCompiler
attribute [local irreducible] Prints Computes
set_option maxHeartbeats 725000

structure Family where
  Index:Type
  source:Index→Files.Word
  value:Index→Files.Word
def Family.FP (A:Family):Prop:=Prints A.source A.value
def Family.join (A B:Family):Family where
  Index:=A.Index⊕B.Index
  source:=Sum.elim (fun a=>pair [false] (A.source a)) (fun b=>pair [true] (B.source b))
  value:=Sum.elim A.value B.value

theorem Family.join_fp (A B:Family): (A.join B).FP ↔ A.FP ∧ B.FP:=by
  constructor
  · intro whole
    exact ⟨((constant A.source [false]).both (copy A.source)).then_ (whole.reindex Sum.inl),
      ((constant B.source [true]).both (copy B.source)).then_ (whole.reindex Sum.inr)⟩
  rintro ⟨left,right⟩
  let tag:A.Index⊕B.Index→Bool:=Sum.elim (fun _=>false) (fun _=>true)
  let s:=(A.join B).source
  have flag:Prints s (fun a=>[tag a]):=by
    let tail_:A.Index⊕B.Index→Files.Word:=Sum.elim A.source B.source
    have eq:s=fun i=>pair [tag i] (tail_ i):=by funext i;cases i <;>rfl
    rw [eq];exact (copy _).first
  apply partition s (A.join B).value tag flag Sum.inl Sum.inr ((copy (s∘Sum.inl)).second.then_ left)
    ((copy (s∘Sum.inr)).second.then_ right)
  intro i;cases i with
  | inl a=>exact .inl ⟨a,rfl,rfl⟩
  | inr b=>exact .inr ⟨b,rfl,rfl⟩

def root:Family:=⟨CNFRoot.Fixed,CNFRoot.fixedSource,CNFRoot.fixedValue⟩
def packet:Family:=⟨Named,Named.file,fun a=>a.job.result⟩
def inherited {α:Type} (r:α→Read):Family:=⟨α,fun a=>(r a).q.source,fun a=>(r a).display⟩
def descendant {α:Type} (z:α→Leaf):Family:=⟨α,fun a=>(z a).r.source,fun a=>(z a).file⟩
def groups {α:Type} (z:α→GroupProduct.Job):Family:=⟨α,GroupProduct.raw z,fun a=>(z a).answer⟩
def modes {α:Type} (z:α→ModePool.Anchor) (ctx:α→Files.Word) (keep:ModePool.Guesses z→Bool):Family:=
  ⟨α,ModePool.src z ctx,ModePool.complete z keep⟩
def prefix_ {α:Type} (z:α→ModePool.Anchor) (p:(a:α)→(z a).f.Pick):Family:=⟨α,ModeCut.raw z p,ModeCut.value z p⟩
def leaves {α:Type} (z:α→Leaf) (ctx:α→Files.Word) (keep:(a:α)→(z a).assignment→Bool):Family:=
  ⟨α,LeafSubset.source z ctx,LeafSubset.result z keep⟩
def probe {α:Type} (z:α→ModeSample.At):Family:=⟨α,ModeSample.file z,ModeSample.value z⟩
def jets {α:Type} (z:α→PublicLagrange.At):Family:=⟨α,PublicLagrange.file z,PublicLagrange.output z⟩
def parent {α:Type} (z:α→Level):Family:=⟨α,PublicHermite.raw z,PublicHermite.output z⟩

theorem inherited_fp {α:Type} (r:α→Read) (hyp:CountsInFP) (original:Archived.OriginalComputes r):(inherited r).FP:=by
  obtain ⟨O,sharp,std,_⟩:=CountCompiler.complete
  exact (Archived.owner r O std original).simulated (RawCount.bits (hyp O sharp))

end Paper7.NativeValueOracle.Addresses
#print axioms Paper7.NativeValueOracle.Addresses.Family.join_fp
#print axioms Paper7.NativeValueOracle.Addresses.inherited_fp
