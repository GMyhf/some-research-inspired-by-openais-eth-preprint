import Paper7.QuantumSamplerOriginalMass
import Paper7.NativeDfsFileSplit

/-! At a live original prefix, the ordinary transition either requests
one more coin, preserving the cached child, or advances to exactly one
new prefix. Its two control bits have the format of the feedback head. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl.Files QuantumMassStage QuantumKernelRequest QuantumGates QuantumFrontier QuantumCircuit QuantumSurd QuantumDyadic
structure Live where
  i:Source
  pre:List Bool
  short:pre.length < i.n
  bits:List Bool
def Live.stage (z:Live):Stage:=live z.i.gs z.i.x z.pre z.bits
def Live.file (z:Live):=pair (QuantumLocalArchive.raw z.i) (pair z.pre z.stage.file)
def fresh (raw pre mass:List Bool):=false::false::false::pair raw (pair pre mass)
def ask (buf:List Bool):=true::false::true::buf
def advanced (d:Bool) (z:Live):=fresh (QuantumLocalArchive.raw z.i) (z.pre++[d])
  (nums (QuantumTrialSource.budget z.i.gs+1) (QuantumOutputs.query z.i.gs z.i.x (z.pre++[d])))
theorem progress (b:Bool):Prints Live.file (advanced b):=by
  let src:=copy Live.file
  let mass:=(src.second.second.then_ ((updated b).reindex Live.stage)).congr (fun z=>retained z.i.gs z.i.x z.pre z.bits z.short b)
  let next:=src.second.first.append (constant Live.file [b])
  exact ((src.first.both (next.both mass)).tag false |>.tag false |>.tag false)
theorem splitBits {α:Type u} (s:α→List Bool) (b:α→Bool) (as:α→List Bool) (h:Prints s (fun i=>b i::as i)):
    Prints s (fun i=>[b i]) ∧ Prints s as:=by
  have packet:=(constant s [true]).both h
  let split:=splitAt_ (fun i=>[b i]) as (fun _=>[true]) (fun _=>rfl)
  have both:=packet.then_ split
  exact ⟨both.first,both.second⟩
def flags (z:Live) (high:Bool):=let f:=QuantumMassStage.verdict z.stage
  f[if high then 0 else 1]?.getD false
theorem bits_ (z:Live):QuantumMassStage.verdict z.stage=[flags z true,flags z false]:=rfl
def result (d:Decision) (z:Live):=match d with | .zero=>advanced false z | .one=>advanced true z | .more=>ask z.file
def decision (z:Live):=cell z.stage.p z.stage.a z.bits.length (extendIndex 0 z.bits)
theorem real (z:Live):decision z=if flags z true then .zero else if flags z false then .one else .more:=by
  have h:=QuantumMassStage.flags.2 z.stage;rw [bits_] at h
  cases a:flags z true <;>cases b:flags z false <;>simpa only [a,b,QuantumTrialSource.decide_,if_true,Bool.false_eq_true,if_false] using h.symm
theorem transition:Prints Live.file (fun z=>result (decision z) z):=by
  let src:=copy Live.file
  have from_:=src.second.second.then_ (QuantumMassStage.flags.1.reindex Live.stage)
  have ran:=from_.congr (fun z=>bits_ z)
  have fs:=splitBits Live.file (fun z=>flags z true) (fun z=>[flags z false]) ran
  let pending:=(src.tag true |>.tag false |>.tag true)
  have chosen:=NativeDfsLeaf.MaskFile.choose fs.1 (progress false) (NativeDfsLeaf.MaskFile.choose fs.2 (progress true) pending)
  apply chosen.congr;intro z;rw [real];cases flags z true <;>cases flags z false <;>rfl
def addCoin (b:Bool) (z:Live):Live:={z with bits:=z.bits++[b]}
def received (b:Bool) (z:Live):=false::b::true::z.file
theorem resumed (b:Bool):Prints (received b) (fun z=>(addCoin b z).file):=by
  let source:=received b
  have orig:Prints source Live.file:=(dropOne (fun _=>false) (fun z:Live=>b::true::z.file)).then_
    ((dropOne (fun _=>b) (fun z:Live=>true::z.file)).then_ (dropOne (fun _=>true) Live.file))
  let states:=orig.second.second
  let updatedStage:=states.first.both ((states.second.first.append (constant source [b])).both states.second.second)
  exact orig.first.both (orig.second.first.both updatedStage)
#print axioms transition
#print axioms resumed
end Paper7.QuantumSamplingBranch
end
