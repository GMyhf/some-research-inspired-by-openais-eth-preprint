import Paper7.NativeDfsRawParameterFields
import Paper7.NativeDfsRawFileLift

/-! Replace the public header on one actual raw file while preserving
its encoded payload and terminator, even if the payload ends in zeros.
No copy of the decoded payload or of its length is an input. -/
noncomputable section
namespace Paper7.NativeValueOracle
open NativeDfsNetwork.Directory.Creation.Assemble NativeDfsControl NativeDfsControl.Files NativeDfsControl.Parts NativeGraphFrame
open NativePhysicalSlots.Stream NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Public
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

theorem after_header {α:Type} (head tail_:α→Files.Word):
    Prints (fun a=>pair (tally (head a).length) (head a++tail_ a)) tail_:=by
  let p:=((second NativeDfsNetwork.Directory.Creation.Assemble.source).drop (first NativeDfsNetwork.Directory.Creation.Assemble.source).size).copy_
  apply primitive _ _ (tagged NativeDfsNetwork.Directory.Creation.Assemble.source p)
  intro a
  let x:=pair (tally (head a).length) (head a++tail_ a)
  let n:=x.length
  have h:=pair_within (original x) (n+1) (n+1) (Nat.lt_succ_self _) (Nat.lt_succ_self _) p
  have wid:=h.2.1.length_.trans (show (tally (head a).length).length=(head a).length by simp [tally])
  have suffix:=((h.2.2).split (first NativeDfsNetwork.Directory.Creation.Assemble.source).size wid).2
  exact h.1.trans ((suffix.raise (Nat.le_succ _)).copied (n+1) (by have:=suffix.room;omega))

def rawHead (hk:k≤252) (v:Fin k→ℕ):Files.Word:=(RawFamily.header v k le_rfl).flatMap (bytes hk)
def rawTail (hk:k≤252) (xs:Files.Word):Files.Word:=(xs.map RawFamily.Token.payload++[RawFamily.Token.end_ (k:=k)]).flatMap (bytes hk)

theorem raw_parts (hk:k≤252) (v:Fin k→ℕ) (xs:Files.Word):
    rawSource hk v xs=rawHead hk v++rawTail hk xs:=by
  simp only [rawSource,RawFamily.binarySource,exact_bytes,RawFamily.file,rawHead,rawTail,
    List.flatMap_append,List.append_assoc]

theorem reheader {α:Type} {src:α→Files.Word} (hk:k≤252) (old next:α→Fin k→ℕ) (xs:α→Files.Word)
    (input:Prints src (fun a=>rawSource hk (old a) (xs a))) (fields:∀i,Prints src (fun a=>tally (next a i))):
    Prints src (fun a=>rawSource hk (next a) (xs a)):=by
  have params (i:Fin k):Prints src (fun a=>tally (old a i)):=input.then_ (raw_field old xs hk i)
  have left:Prints src (fun a=>rawHead hk (old a)):=emits_header src hk old params k le_rfl
  have split_:Prints src (fun a=>rawHead hk (old a)++rawTail hk (xs a)):=input.congr (fun _=>raw_parts ..)
  have tail_:Prints src (fun a=>rawTail hk (xs a)):=(left.length_.both split_).then_ (after_header _ _)
  have new_:Prints src (fun a=>rawHead hk (next a)):=emits_header src hk next fields k le_rfl
  exact (new_.append tail_).congr (fun a=>(raw_parts hk (next a) (xs a)).symm)

end Paper7.NativeValueOracle
#print axioms Paper7.NativeValueOracle.reheader
