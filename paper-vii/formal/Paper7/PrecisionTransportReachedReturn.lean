import Paper7.PrecisionTransportActualBudget
import Paper7.NativeDfsOriginShiftFile
import Paper7.AlgebraNativeInputWords

/-! The returned word is read by one upper slice per coordinate.
The header of this physical call is reconstructed from the same
parent graph, requested width and occupied accumulator file.
The number of coordinates is measured from that file. -/
noncomputable section
namespace Paper7.NativeRow.PublicFile.Original.FinalReturn
open NativeDfsControl NativeDfsControl.Files NativeDfsActive.History NativeDfsOrigin
  NativeValueOracle NativeBinary NativeFinite FinitePrecision PermissionCoordinateInput
  CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints
def A_ (b:Level):=budget b.s.a b.z.u b.s.E
structure Data (Y:Type) (B:Y→ℕ) where
  parent:Y
  p:ℕ
  slots:ℕ
  acc:ℕ→FinitePrecision.Word (B parent+(p+1))
abbrev Job:=Data Level A_
attribute [local irreducible] A_
def payload (j:Job):Files.Word:=words (A_ j.parent+(j.p+1)) j.slots j.acc
def source (j:Job):Files.Word:=Files.pair (PublicSweep.raw j.parent) (Files.pair (tally j.p) (payload j))
def out (j:Job):Files.Word:=words (j.p+1) j.slots (fun i=>publicShift (j.p+1) (A_ j.parent) (j.acc i))
theorem physical:Prints source out:=by
  let c:=copy source;let B:=fun j:Job=>A_ j.parent;let P:=fun j:Job=>j.p+1;let W:=fun j:Job=>B j+P j
  have b:Prints source (fun j=>tally (B j)):=by
    have g:Prints source (fun j=>tally (budget j.parent.s.a j.parent.z.u j.parent.s.E)):=c.first.then_ (guard.reindex (fun j:Job=>j.parent))
    exact g.congr (fun j=>congrArg tally (show budget j.parent.s.a j.parent.z.u j.parent.s.E=A_ j.parent by unfold A_;rfl))
  have p:Prints source (fun j=>tally (P j)):=c.second.first.successor
  have full:Prints source (fun j=>tally (W j)):=b.tallyAdd p
  have data_:Prints source payload:=c.second.second
  have pos (j:Job):0<W j:=Nat.add_pos_right _ (Nat.succ_pos _)
  have n:Prints source (fun j=>tally j.slots):=by
    apply (NativePublicNumbers.quotient_from source (fun j=>(payload j).length) W pos data_.length_ full).congr
    intro j;apply congrArg tally;change (words (W j) j.slots j.acc).length/W j=j.slots
    rw [bytes,Nat.mul_div_cancel _ (pos j)]
  let dims:=fun j:Job=>ShiftFile.params (B j) (P j) j.slots
  have fields (i:Fin 3):Prints source (fun j=>tally (dims j i)):=by fin_cases i;exact b;exact p;exact n
  have file:=Files.frame source (by decide:3≤252) dims payload fields data_
  obtain ⟨D,o,F,C,e,clock,run_⟩:=ShiftFile.ordinary
  exact file.raw clock (fun j=>run_ (B j) (P j) j.slots j.acc)
variable {A J:Type} [CommRing A] [Algebra TruncatedProbeMenu.Base A] [Fintype J]
theorem coordinate (b:Module.Basis J TruncatedProbeMenu.Base A) (lv:Level) (w:ℕ)
    (x:NativeWords.Word A (A_ lv+w)) (i:J):
    publicShift w (A_ lv) (coord b (A_ lv+w) x i)=coord b w (divide b w (A_ lv) x) i:=by
  rw [divide,coord_pack]
end Paper7.NativeRow.PublicFile.Original.FinalReturn
#print axioms Paper7.NativeRow.PublicFile.Original.FinalReturn.physical
#print axioms Paper7.NativeRow.PublicFile.Original.FinalReturn.coordinate
