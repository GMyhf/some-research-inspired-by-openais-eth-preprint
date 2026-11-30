import Paper7.QuantumCoordinateWidthFile
import Paper7.QuantumTrialOriginalCost
import Paper7.NativeDfsFileTerms

/-! A fair-coin comparison starts with the signed words actually
returned for the parent and the zero child. The new work width is
computed from the accumulated live coin prefix and the source budget. -/
noncomputable section
namespace Paper7.QuantumMassStage
open NativeBinary NativeMonicHorner NativeDfsControl.Files QuantumSurd QuantumComparison QuantumDyadic QuantumTrialSource
open WordSimulation.MultiTape CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
def coords (p:Pair):Fin 4→ℤ:=![p.a,p.b,0,-p.b]
def nums (k:ℕ) (p:Pair):=pair (tally k) (coefficients (k+1) 3 (coords p))
theorem project {α:Type u} (src:α→List Bool) (K W:α→ℕ) (p:α→Pair) (j:Fin 4)
    (ret:Prints src (fun x=>nums (K x) (p x))) (width:Prints src (fun x=>tally (W x)))
    (cap:∀x,(coords (p x) j).natAbs<2^(K x)):
    Prints src (fun x=>encode (W x) (coords (p x) j:FinitePrecision.Word (W x))):=by
  let v:=fun x=>QuantumCoordinateWidth.params (K x) (W x)
  have dim (i:Fin 2):Prints src (fun x=>tally (v x i)):=by fin_cases i;exact ret.first;exact width
  have f:=frame src (by decide:2≤252) v _ dim ret.second
  obtain ⟨D,o,F,A,e,clock,r⟩:=QuantumCoordinateWidth.one j
  exact f.raw clock (fun x=>r (K x) (W x) (coords (p x)) (cap x))
structure Stage where
  H:ℕ
  kp:ℕ
  ka:ℕ
  p:Pair
  a:Pair
  bs:List Bool
  pcap:∀j,(coords p j).natAbs<2^kp
  acap:∀j,(coords a j).natAbs<2^ka
  pbound:∀b,(data_ p b).natAbs≤2^H
  abound:∀b,(data_ a b).natAbs≤2^H
def Stage.file (z:Stage):=pair (tally z.H) (pair z.bs (pair (nums z.kp z.p) (nums z.ka z.a)))
def Stage.w (z:Stage):=QuantumTrialSource.width_ z.H z.bs.length
theorem width:Prints Stage.file (fun z=>tally z.w):=by
  let src:=copy Stage.file
  let h:=src.first;let t:=src.second.first.length_
  exact (((h.tallyAdd t).tallyAdd (constant Stage.file (tally 1))).tallyTimes 2 |>.tallyAdd (constant Stage.file (tally 3)))
theorem data_ (p a:Pair) (h t:ℕ):let w:=QuantumTrialSource.width_ h t
    coefficientWords h t p a=encode w (p.a:FinitePrecision.Word w)++(encode w (p.b:FinitePrecision.Word w)++
      (encode w (a.a:FinitePrecision.Word w)++encode w (a.b:FinitePrecision.Word w))):=by
  simp only [coefficientWords,NativeMoment.blocks,show List.range 4=[0,1,2,3] from rfl,List.flatMap_cons,List.flatMap_nil,entry,List.append_nil]
theorem stage:Prints Stage.file (fun z=>Fields.bits (QuantumTrialSource.file z.H z.p z.a z.bs)):=by
  let src:=copy Stage.file;let p:=src.second.second.first;let a:=src.second.second.second
  let r0:=project Stage.file Stage.kp Stage.w Stage.p 0 p width (fun z=>z.pcap 0)
  let r1:=project Stage.file Stage.kp Stage.w Stage.p 1 p width (fun z=>z.pcap 1)
  let a0:=project Stage.file Stage.ka Stage.w Stage.a 0 a width (fun z=>z.acap 0)
  let a1:=project Stage.file Stage.ka Stage.w Stage.a 1 a width (fun z=>z.acap 1)
  have coeffs:Prints Stage.file (fun z=>coefficientWords z.H z.bs.length z.p z.a):=
    (r0.append (r1.append (a0.append a1))).congr (fun z=>(data_ z.p z.a z.H z.bs.length).symm)
  let v:=fun z:Stage=>QuantumTrialSource.params z.H z.bs.length
  have fields (j:Fin 2):Prints Stage.file (fun z=>tally (v z j)):=by fin_cases j;exact src.first;exact src.second.first.length_
  exact frame Stage.file (by decide:2≤252) v _ fields (coeffs.append src.second.first)
def verdict (z:Stage):=let t:=z.bs.length;let j:=extendIndex 0 z.bs
  [compare (scale (j+1) z.p) (scale (2^t) z.a),compare (scale (2^t) z.a) (scale j z.p)]
theorem flags:Prints Stage.file verdict ∧ ∀z,decide_ (verdict z)=cell z.p z.a z.bs.length (extendIndex 0 z.bs):=by
  obtain ⟨D,o,f,A,e,clock,correct⟩:=QuantumTrialSource.ordinary
  have out (z:Stage):=correct z.H z.p z.a z.bs z.pbound z.abound
  exact ⟨stage.raw clock (fun z=>(out z).1),fun z=>(congrArg decide_ (out z).1.symm).trans (out z).2⟩
#print axioms flags
end Paper7.QuantumMassStage
end
