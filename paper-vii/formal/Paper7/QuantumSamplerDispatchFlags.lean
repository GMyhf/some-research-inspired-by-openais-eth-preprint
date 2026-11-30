import Paper7.QuantumSamplerBootFile
import Paper7.NativeDfsPolynomialChoice
import Paper7.NativeDfsComparedFields

/-! An ordinary parser distinguishes fresh nodes from a returned fair
bit. A fresh file causes a new marginal query precisely below the
physically measured circuit width. -/
noncomputable section
namespace Paper7.QuantumSamplingBranch
open NativeDfsControl.Files QuantumMassStage
inductive Packet where
  | fresh_ (z:Frame)
  | coin (z:Bool×Live)
def Packet.coinBit:Packet→Bool | .fresh_ _=>false | .coin z=>z.1
def Packet.isCoin:Packet→Bool | .fresh_ _=>false | .coin _=>true
def Packet.tail:Packet→List Bool
  | .fresh_ z=>pair (QuantumLocalArchive.raw z.i) (pair z.pre z.mass)
  | .coin z=>z.2.file
def Packet.file (p:Packet):=false::p.coinBit::p.isCoin::p.tail
def Packet.hard:Packet→Bool
  | .fresh_ z=>decide (z.pre.length<z.i.n)
  | .coin _=>false
def Frame.node (z:Frame) (short:z.pre.length<z.i.n):Node:=⟨z.i,z.pre,short⟩
def Frame.out (z:Frame):=if short:z.pre.length<z.i.n then
    let u:=z.node short;result (decision u.live) u.live
  else z.finished
def Packet.out:Packet→List Bool
  | .fresh_ z=>z.out
  | .coin z=>result (decision (addCoin z.1 z.2)) (addCoin z.1 z.2)
theorem short_flag:Prints Frame.file (fun z=>[decide (z.pre.length<z.i.n)]):=by
  let len:=lengths.2.both lengths.1
  apply (len.then_ (lessThan _ _)).congr
  intro z;simp [tally]
theorem coin_flag:Prints Packet.file (fun p=>[p.isCoin]):=by
  let minus:=dropOne (fun _:Packet=>false) (fun p=>p.coinBit::p.isCoin::p.tail)
  let inner:=minus.then_ (dropOne Packet.coinBit (fun p=>p.isCoin::p.tail))
  exact (splitBits Packet.file Packet.isCoin Packet.tail inner).1
theorem hard_flag:Computes Packet.file (fun p=>[p.hard]):=by
  apply Computes.partition Packet.file (fun p=>[p.hard]) Packet.isCoin coin_flag Packet.fresh_ Packet.coin
  · exact short_flag.computes
  · exact (constant (Packet.file∘Packet.coin) [false]).computes
  · intro v;cases v with
    | fresh_ z=>exact Or.inl ⟨z,rfl,rfl⟩
    | coin z=>exact Or.inr ⟨z,rfl,rfl⟩
def tagFile (p:Packet):=p.hard::p.file
theorem routed:Computes Packet.file tagFile:=hard_flag.append (copy Packet.file).computes
abbrev Cheap:={p:Packet // p.hard=false}
abbrev Leaf:={f:Frame // ¬f.pre.length<f.i.n}
def leaf (f:Leaf):Cheap:=⟨.fresh_ f.1,by simp [Packet.hard,f.2]⟩
def afterCoin (v:Bool×Live):Cheap:=⟨.coin v,rfl⟩
theorem cheap:Computes (fun p:Cheap=>p.1.file) (fun p=>p.1.out):=by
  apply Computes.partition _ _ (fun p:Cheap=>p.1.isCoin) (coin_flag.reindex Subtype.val) leaf afterCoin
  · apply (terminal_file.reindex (fun i:Leaf=>i.1)).computes.congr
    intro i;change i.1.finished=i.1.out;simp [Frame.out,i.2]
  · exact on_coin.computes
  · rintro ⟨p,h⟩;cases p with
    | fresh_ z=>
      have l:¬z.pre.length<z.i.n:=by simpa [Packet.hard] using h
      exact Or.inl ⟨⟨z,l⟩,rfl,rfl⟩
    | coin z=>exact Or.inr ⟨z,rfl,rfl⟩
#print axioms hard_flag
#print axioms cheap
end Paper7.QuantumSamplingBranch
end
