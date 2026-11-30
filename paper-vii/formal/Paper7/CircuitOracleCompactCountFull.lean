import Paper7.CircuitOracleCompactCountTapes
import Paper7.CircuitOracleCompactOverlayReturn
import Paper7.CircuitOracleCompactShiftDigits

namespace Paper7.CircuitLanguages.Relativized.CompactCount
open WordSimulation.MultiTape Preparation Counter Probes Gates CompactWords ReductionLanguages

def machine (a : Exponent):=Overlay.homed (twoFiles a) (digits a) (padded a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem full (a : Exponent):∃K D,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=machine a;let x:=Fields.word (File.write c)
    let v:=Nat.card (Coordinates.Accept c A)
    ∃t≤K*(x.1+w+1)^D*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (padded a)=0 ∧
      S.tape (padded a)=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (w+1) v)) ∧
      CircuitEncoding.Code.readNumber (w+1) (List.ofFn (fun i : Fin (w+1)=>S.tape (padded a) (i.val:ℤ) 0))=some (v,[]):=by
  obtain ⟨p,e,first⟩:=ready a
  have poly:PolyBound (fun n=>p*(n+1)^e+(2*(n+1)+4)):=
    ((PolyBound.constant p).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)).add
      (((PolyBound.constant 2).mul (PolyBound.identity.add (PolyBound.constant 1))).add (PolyBound.constant 4))
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro raw w c
  let A:=(CircuitScheme.scheme a.ticks).oracle raw
  let x:=Fields.word (File.write c)
  let E:=2^(a.ticks w)
  let u:=(names c).length
  let orig:=Nat.card (Coordinates.Accept c A)
  let small:=CircuitEncoding.Code.field (u+1) (Nat.card (Coordinates.Accept (dense c) A))
  let total:=CircuitEncoding.Code.field (w+1) orig
  have len:small.length=u+1:=CircuitEncoding.Code.field_length ..
  have uw:u≤w:=dense_width c
  obtain ⟨n,hn,halt,srcHead,srcFile,dstHead,dstFile⟩:=first raw c
  obtain ⟨t,limit,done,home,media⟩:=Overlay.printed (twoFiles a) (digits a) (padded a) (disjoint a) A x n (w+1) small
    (by rw [len];omega) halt srcHead dstHead srcFile dstFile
  have shape:small++List.replicate (w+1-small.length) false=total:=by
    rw [len,show w+1-(u+1)=w-u by omega];exact CompactPad.full_field c A
  rw [shape] at media
  have extra:2*(w+1)+4≤(2*(x.1+w+1)+4)*E:=(show 2*(w+1)+4≤2*(x.1+w+1)+4 by omega).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*(x.1+w+1)+4) (show 1≤E from Nat.one_le_two_pow))
  have clock:t≤(p*(x.1+w+1)^e+(2*(x.1+w+1)+4))*E:=by
    rw [Nat.add_mul];change n≤p*(x.1+w+1)^e*E at hn;omega
  refine ⟨t,clock.trans (Nat.mul_le_mul_right E (cap (x.1+w))),done,home,media,?_⟩
  have read_:List.ofFn (fun i : Fin (w+1)=>RawWriter.sourceCell (Fields.word total) (i.val:ℤ) 0)=total:=by
    have z:=Counter.reverse_output total.reverse
    simpa only [List.length_reverse,show total.length=w+1 from CircuitEncoding.Code.field_length ..,List.reverse_reverse,output_cells] using z
  have ext_:∀i : Fin (w+1),((machine a).execute A 0 ((machine a).initial x) t).tape (padded a) (i.val:ℤ) 0=
      RawWriter.sourceCell (Fields.word total) (i.val:ℤ) 0:=fun i=>congrFun (congrFun media (i.val:ℤ)) 0
  change CircuitEncoding.Code.readNumber (w+1) (List.ofFn (fun i : Fin (w+1)=>((machine a).execute A 0 ((machine a).initial x) t).tape (padded a) (i.val:ℤ) 0))=_
  rw [(congrArg List.ofFn (funext ext_)).trans read_]
  simpa only [total,List.append_nil] using CircuitEncoding.Code.read_field (w+1) orig (CompactPad.count_fits c A) []

end Paper7.CircuitLanguages.Relativized.CompactCount
#print axioms Paper7.CircuitLanguages.Relativized.CompactCount.full

