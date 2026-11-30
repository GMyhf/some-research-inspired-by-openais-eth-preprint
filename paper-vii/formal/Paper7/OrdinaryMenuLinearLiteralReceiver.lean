import Paper7.OrdinaryMenuOrdinalPhysicalRate

/-! Both promise models receive just the words of the two literal named
permission files. The queried bit is the parity of the corresponding
full model count. Repeated words and adaptive addresses are unrestricted. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.Observations.SourcePair
open OrdinaryMenuPermission OrdinaryMenuReceiver FinitePrecision HCSwitch PermanentEncoding
open OrdinaryMenuCore.Padded OrdinaryMenuThreshold.CountSchedule MeasureTheory
open scoped Classical
attribute [local irreducible] receiverFormula receiverOwner receiverTables Observations.words Observations.value
variable {n K:ℕ} (p:SourcePair n K) (active_:SourceSchedule.cutoff 3≤level p.shape)
  {P I:Type} (A:P→Type) [∀z,CommRing (A z)] (q:I→(z:P)×Read p.a p.h (A z))
  (base:∀z,TruncatedProbeMenu.Base→+*A z)
abbrev parity (j:Bool):Bool:=(Nat.card (OrdinaryMenuThreshold.Model (p.source j))).testBit 0
theorem counted (j:Bool):p.parity j=bit p.root p.rep j:=
  congrArg (fun n:ℕ=>n.testBit 0) (OrdinaryMenuCore.Padded.value (p.original j) p.flags)
theorem counted_bit (j:Bool):p.parity j=j:=(p.counted j).trans (bit_eq p.root p.rep j)
include base in
theorem agreement (i:I):AgreeAt (power (q i).2.item) (p.literalWord active_ A q i):=by
  intro k fit paid
  rw [p.literal_word,p.literal_word]
  exact Observations.agree p.root p.rep (p.packing active_) A q base i k fit paid
variable {b:ℕ} (paid:∀i,b≤power (q i).2.item)
include paid base in
theorem literal_path {State:Type} {c:ℕ} (D:Receiver (fun i=>(q i).2.width) (p.literalWord active_ A q) State c)
    {s tr tr' flag flag'} (l:D.Run false s tr flag) (r:D.Run true s tr' flag') (z:flag=p.parity false) (o:flag'=p.parity true):
    ∃state∈tr,∃a∈(D.view state).paths,b<(D.view state).k+a.sum ∧ b+1-c≤a.sum:=by
  apply D.charged l r _ b (fun i k fit small=>p.agreement active_ A q base i k fit (small.trans (paid i)))
  rw [z,o,p.counted_bit,p.counted_bit]
  decide
include paid base in
theorem literal_box [Fintype I] [DecidableEq I] {d u:ℕ} {ps:List (List ℕ)}
    {out:Box (fun i=>2^(q i).2.width)→FinitePrecision.Word u}
    (g:ProfileGate (fun i=>2^(q i).2.width) ps u out) (one:1≤u)
    (right:∀j:Bool,narrow one (out (fun i=>asPoint (p.literalWord active_ A q i j)))=((p.parity j).toNat:FinitePrecision.Word 1))
    (pos:0<b) (depth:0<d) (ht:∀a∈ps,a.length≤d):
    ∃path∈ps,b≤depthOfSchedule path ∧ ∃e∈path,2^(b/d+(if b%d=0 then 0 else 1))-1≤e:=
  Observations.box p.root p.rep (p.packing active_) A q base paid g one (by simpa only [p.literal_word,p.counted] using right)
    pos depth ht
include paid base in
theorem literal_fair {State Ω:Type} {c:ℕ} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (D:Ω→Receiver (fun i=>(q i).2.width) (p.literalWord active_ A q) State c) (start:Ω→State)
    (out:Ω→Bool→Bool) (trace:Ω→Bool→List State) (runs:∀x e,(D x).Run e (start x) (trace x e) (out x e))
    (low:∀x s,s∈trace x false→((D x).view s).k+((D x).view s).loss≤b):
    (∫x,(correct (out x false) (p.parity false)+correct (out x true) (p.parity true))/2 ∂μ)=1/2:=by
  simp only [p.counted_bit]
  exact OrdinaryMenuReceiver.fair D start out trace runs b (fun i k fit small=>p.agreement active_ A q base i k fit (small.trans (paid i))) low μ
theorem supported_sharp (different:∃i,p.literalWord active_ A q i false≠p.literalWord active_ A q i true):
    let w:=p.literalWord active_ A q
    let m:=minimum (fun i=>(q i).2.width) w different
    (∀i,AgreeAt m (w i)) ∧ ∃i,m<(q i).2.width ∧ (∀z∈[w i false,w i true],2^m∣(z-w i false).val) ∧
      ((↑((w i false-w i false).val/2^m):FinitePrecision.Word 1)=0 ∧
       (↑((w i true-w i false).val/2^m):FinitePrecision.Word 1)=1):=
  sharp_minimum _ _ different
end Paper7.OrdinaryMenuPublic.Observations.SourcePair
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.counted_bit
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.literal_path
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.literal_box
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.literal_fair
#print axioms Paper7.OrdinaryMenuPublic.Observations.SourcePair.supported_sharp
