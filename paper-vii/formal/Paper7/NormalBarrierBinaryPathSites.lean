import Paper7.NormalBarrierBinaryPathBlockFile
import Paper7.NativeValueCommonDispatch
import Paper7.NormalBarrierOwnedEntryFile

/-! The one ordinary Boolean entry reader handles the original gate DAGs,
all three-port taps, both boundary tensors, the state matrices, and each
two-port equality introduced for bipartiteness. -/
noncomputable section
namespace Paper7.NormalBarrier.BinaryPath
open StatePath LiteralBasis QuadraticVerifier BinaryModulus
open RankReduction.Tape (bit)
open NativeDfsControl NativeDfsControl.Files NativeValueOracle NativeDfsLeaf
open CircuitEncoding WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints Computes

structure EndPoint where
  w:ℕ
  f:Fin (degree w)→Bit
  s:State (bundleBits w)
def EndPoint.source (p:EndPoint):=pair (tally p.w) (pair (List.ofFn (fun i=>bit (p.f i))) (List.ofFn p.s))
def EndPoint.bit (p:EndPoint):=RankReduction.Tape.bit (dual (B p.w) p.f (basisValue (B p.w) (enough_states p.w) p.s))
theorem EndPoint.output:Prints EndPoint.source (fun p=>[p.bit]):=by
  have src:=copy EndPoint.source
  have k:=rank_file EndPoint.s src.second.second (src.first.then_ (degreeBytes.reindex EndPoint.w))
  apply (Rows.readDefault src.second.first k).congr;intro p
  rw [EndPoint.bit,endCode]
  by_cases h:rank_ p.s<degree p.w
  · simp [h]
  · rw [dif_neg h,List.getElem?_eq_none (by rw [List.length_ofFn];omega)]
    decide

structure StartPoint where
  w:ℕ
  s:State (bundleBits w)
def StartPoint.source (p:StartPoint):=pair (tally p.w) (List.ofFn p.s)
def StartPoint.bit (p:StartPoint):=decide (p.s=initial (enough_states p.w) (unitState p.w))
theorem StartPoint.output:Prints StartPoint.source (fun p=>[p.bit]):=by
  have raw:=copy StartPoint.source
  have k:=rank_file StartPoint.s raw.second (raw.first.then_ (degreeBytes.reindex StartPoint.w))
  apply (Rows.present k (constant StartPoint.source (tally 0))).congr;intro p
  simp only [Rows.tallyEq,StartPoint.bit]
  apply congrArg List.singleton;apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq];exact (startCode (enough_states p.w) (unitState p.w) p.s).symm

structure Tap where
  old:Bool
  stub:Bool
  port:Bool
def Tap.source (a:Tap):=pair [a.old] (pair [a.stub] [a.port])
def Tap.bit (a:Tap):=decide (a.old=a.stub ∧ a.old=a.port)
theorem Tap.output:Prints Tap.source (fun a=>[a.bit]):=by
  let p:=copy Tap.source
  have left:=Rows.present p.first p.second.first
  have right:=Rows.present p.first p.second.second
  apply (MaskFile.choose left right (constant Tap.source [false])).congr
  intro a;rcases a with ⟨x,y,z⟩;cases x <;>cases y <;>cases z <;>decide
def eqSource (a:Bool×Bool):=pair [a.1] [a.2]
def eqOutput (a:Bool×Bool):=[decide (a.1=a.2)]
theorem eqFile:Prints eqSource eqOutput:=by
  apply (Rows.present (copy eqSource).first (copy eqSource).second).congr
  intro a;simp [eqOutput]

abbrev Gate:=BinaryModulus.Physical.Predicate.Evaluation
def gateSource (a:Gate):=BinaryModulus.Physical.Predicate.evaluationSource a
def gateResult (a:Gate):=[a.C.eval a.y]
abbrev Sites:=Gate⊕(Tap⊕(Block⊕(StartPoint⊕(EndPoint⊕(Bool×Bool)))))
def source:Sites→Word:=Common.marked gateSource (Common.marked Tap.source (Common.marked Block.source
  (Common.marked StartPoint.source (Common.marked EndPoint.source eqSource))))
def result:Sites→Word:=Sum.elim gateResult (Sum.elim (fun a=>[a.bit]) (Sum.elim
  (fun a=>[bit (StatePath.entry (B a.w) (enough_states a.w) (multiplier a.z a.x a.j) a.s a.t)])
    (Sum.elim (fun a=>[a.bit]) (Sum.elim (fun a=>[a.bit]) eqOutput))))
theorem sites_file:Prints source result:=
  Common.files BinaryModulus.Physical.Predicate.original (Common.files Tap.output (Common.files Block.callback
    (Common.files StartPoint.output (Common.files EndPoint.output eqFile))))
end Paper7.NormalBarrier.BinaryPath
#print axioms Paper7.NormalBarrier.BinaryPath.sites_file
