import Paper7.NormalBarrierBinaryPathGroups
import Paper7.NormalBarrierBinaryPathAddress
import Paper7.NormalBarrierOwnedTemplateFiles

/-! At a real block, the local request has just its copied witness bits
and its two state bundles. Public seed coordinates are looked up from
the shared directory by the old witness number. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open LiteralBasis StatePath BinaryModulus NativeDfsControl NativeDfsControl.Files NativeValueOracle
open OwnedTemplateFiles WordClass.Physical QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

structure Block where
  w:ℕ
  z:Fin w→K w
  x:Fin w→Bool
  j:Fin (groups w (bundleBits w))
  s:State (bundleBits w)
  t:State (bundleBits w)
def Block.gate (a:Block):=job a.w a.z a.x a.j a.s a.t
def Block.weights (a:Block):=table (fun i=>RawTape.bits (word a.w (a.z i)))
def Block.localBits (a:Block):=List.ofFn (fun i=>a.x (member a.j i))
def Block.source (a:Block):=pair (tally a.w) (pair a.weights
  (pair (tally a.j.val) (pair a.localBits (pair (List.ofFn a.s) (List.ofFn a.t)))))
def Block.cap (a:Block):=arity a.j
abbrev Slot:=(a:Block)×Fin a.cap
def Slot.source (s:Slot):=pair s.1.source (tally s.2.val)
def Slot.index (s:Slot):=member s.1.j s.2
def Slot.atom (s:Slot):=Rows.Query.atom (s.1.x s.index,word s.1.w (s.1.z s.index))
theorem Slot.index_file:Prints Slot.source (fun s=>tally s.index.val):=by
  have raw:=copy Slot.source
  have j:=raw.first.second.second.first
  have b:Prints Slot.source (fun a=>tally (bundleBits a.1.w)):=
    raw.first.second.second.second.second.first.length_.congr (fun _=>congrArg tally List.length_ofFn)
  exact (ChoiceGrid.multiply j b).tallyAdd raw.second
theorem Slot.ordinary:Prints Slot.source Slot.atom:=by
  let raw:=copy Slot.source
  let factors:=fun p:Slot=>fun i:Fin p.1.w=>RawTape.bits (word p.1.w (p.1.z i))
  have z:=OwnedTemplateFiles.select factors raw.first.second.first Slot.index Slot.index_file
  have b:Prints Slot.source (fun s=>[s.1.x s.index]):=by
    apply (Rows.readDefault raw.first.second.second.second.first raw.second).congr
    intro s;change [(List.ofFn (fun i=>s.1.x (member s.1.j i)))[s.2.val]?.getD false]=_
    have bound:s.2.val<arity s.1.j:=s.2.isLt
    simp only [List.getElem?_ofFn,dif_pos bound,Option.getD_some,Slot.index]
    rfl
  exact b.both z

theorem Block.body:Prints Block.source (fun a=>pair (FoldFiles.frames a.gate.entries) (pair (tally a.gate.i) (tally a.gate.j))):=by
  have raw:=copy Block.source
  have card:Prints Block.source (fun p=>tally p.cap):=
    raw.second.second.second.first.length_.congr (fun p=>congrArg tally (List.length_ofFn (f:=fun i=>p.x (member p.j i))))
  have bank:=OwnedTemplateFiles.collect Block.source Block.cap (fun a i=>Slot.atom ⟨a,i⟩) card Slot.ordinary
  have input:=raw.second.second.second.second.first
  have output:=raw.second.second.second.second.second
  have dim:=raw.first.then_ (degreeBytes.reindex Block.w)
  have i:=rank_file Block.s input dim
  have k:=rank_file Block.t output dim
  apply (bank.both (i.both k)).congr
  intro a;unfold Rows.Query.entries Block.gate job intervalFactors;rw [List.map_ofFn];rfl

def Block.prepared (a:Block):=pair (RawTape.bits (FieldModulus.coefficients (n a.w))) a.source
theorem Block.prepare:Prints Block.source Block.prepared:=
  ((copy Block.source).first.then_ (modulusBytes.reindex Block.w)).both (copy Block.source)
theorem Block.from_cache:Prints Block.prepared (fun a=>a.gate.source):=
  (copy Block.prepared).first.both ((copy Block.prepared).second.then_ Block.body)
theorem Block.actual:Prints Block.source (fun a=>a.gate.source):=Block.prepare.then_ Block.from_cache
theorem Block.stored_callback:Prints Block.prepared (fun a=>[QuadraticVerifier.RankReduction.Tape.bit
    (StatePath.entry (B a.w) (enough_states a.w) (multiplier a.z a.x a.j) a.s a.t)]):=by
  apply (Block.from_cache.then_ (Rows.ordinary.reindex Block.gate)).congr
  intro a;apply congrArg List.singleton
  exact (job_value a.w a.z a.x a.j a.s a.t).trans (exactEntry a.w a.z a.x a.j a.s a.t)

theorem Block.callback:Prints Block.source (fun a=>[QuadraticVerifier.RankReduction.Tape.bit
    (StatePath.entry (B a.w) (enough_states a.w) (multiplier a.z a.x a.j) a.s a.t)]):=by
  apply (Block.actual.then_ (Rows.ordinary.reindex Block.gate)).congr
  intro a;apply congrArg List.singleton
  exact (job_value a.w a.z a.x a.j a.s a.t).trans (exactEntry a.w a.z a.x a.j a.s a.t)
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.Block.actual
#print axioms Paper7.NormalBarrier.BinaryPath.Block.callback
