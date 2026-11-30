import Paper7.CircuitOracleCompactPadPrepare
import Paper7.CircuitOracleCompactCanonicalCount
import Paper7.CircuitOracleCompactCallMedia
import Paper7.CircuitOracleCompactSAT

namespace Paper7.CircuitLanguages.Relativized.CompactCount
open WordSimulation.MultiTape Preparation Counter Probes Gates CompactWords ReductionLanguages

def twoFiles (a : Exponent):=Handoff.call CompactPad.prepare CompactPad.canonical (normalized a)
def digits (a : Exponent):=Preparation.slot CompactPad.canonical (CircuitCount.result a)
def keep (i : Fin K) (_ : Relativized.Machine q k):Fin (K+k):=i.castAdd k
def padded (a : Exponent):=keep CompactPad.padding (normalized a)

theorem disjoint (a : Exponent):digits a≠padded a:=Ne.symm (CompactPad.separate CompactPad.padding_ne (CircuitCount.result a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 16384 in
theorem ready (a : Exponent):∃K D,∀(r : Raw→Bool) {w : ℕ} (c : Circuit w),
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let M:=twoFiles a;let x:=Fields.word (File.write c)
    let u:=(names c).length;let v:=Nat.card (Coordinates.Accept (dense c) A)
    ∃t≤K*(x.1+w+1)^D*2^(a.ticks w),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (digits a)=0 ∧ S.tape (digits a)=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (u+1) v)) ∧
        S.head (padded a)=0 ∧ S.tape (padded a)=RawWriter.sourceCell (Fields.word (List.replicate (w+1) false)):=by
  obtain ⟨p,e,first⟩:=CompactPad.before_count
  obtain ⟨k,d,second⟩:=compact a
  have poly:PolyBound (fun n=>p*(n+1)^e+1+k*(n+1)^d):=
    (((PolyBound.constant p).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)).add (PolyBound.constant 1)).add
      ((PolyBound.constant k).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow d))
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro r w c
  let C:=dense c
  let x:=Fields.word (File.write c)
  let y:=Fields.word (File.write C)
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  let E:=2^(a.ticks w)
  obtain ⟨n,hn,halt,home,file,padHead,padFile⟩:=first c
  obtain ⟨u,hu,done,back,bits⟩:=second r C (bounded c)
  obtain ⟨t,ht,stop,ports,saved⟩:=Handoff.media CompactPad.prepare CompactPad.canonical (normalized a) A x y n u
    halt home (fun z j=>congrFun (congrFun file z) j) done
  obtain ⟨actual,mapped⟩:=ports (CircuitCount.result a)
  obtain ⟨still,space⟩:=saved CompactPad.padding CompactPad.padding_ne
  have smaller:y.1≤x.1:=size_bound c
  have len:y.1+1≤x.1+w+1:=by omega
  have expo:2^(a.ticks (names c).length)≤E:=Nat.pow_le_pow_right (by decide) (CompactOutput.ticks_le a (dense_width c))
  have late:u≤k*(x.1+w+1)^d*E:=hu.trans (Nat.mul_le_mul (Nat.mul_le_mul_left k (Nat.pow_le_pow_left len d)) expo)
  have early:n+1≤(p*(x.1+w+1)^e+1)*E:=(Nat.add_le_add_right hn 1).trans
    (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (p*(x.1+w+1)^e+1) (show 1≤E from Nat.one_le_two_pow))
  have total:t≤(p*(x.1+w+1)^e+1+k*(x.1+w+1)^d)*E:=by rw [Nat.add_mul];exact ht.trans (Nat.add_le_add early late)
  exact ⟨t,total.trans (Nat.mul_le_mul_right E (cap (x.1+w))),stop,actual.trans back,mapped.trans bits,still.trans padHead,space.trans padFile⟩

end Paper7.CircuitLanguages.Relativized.CompactCount
#print axioms Paper7.CircuitLanguages.Relativized.CompactCount.ready


