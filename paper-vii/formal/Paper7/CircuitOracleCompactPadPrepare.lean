import Paper7.CircuitOracleCompactWidthPad
import Paper7.CircuitOracleCompactPhysical

namespace Paper7.CircuitLanguages.Relativized.CompactPad
open WordSimulation.MultiTape Preparation ReductionLanguages Gates CompactWords

def prepare:=Preparation.call blankMachine src CompactOutput.transducer
def canonical:Fin prepare.k:=Preparation.slot src CompactOutput.destination
def padding:Fin prepare.k:=out.castAdd CompactOutput.transducer.k

theorem separate {k r : ℕ} {a b : Fin k} (dif:a≠b) (j : Fin r):a.castAdd r≠Preparation.slot b j:=by
  intro eq
  have empty:=(disjoint_right b a r dif)
  change a.castAdd r=(rightLayout b r).slot j at eq
  rw [eq,(rightLayout b r).lookup_slot] at empty
  contradiction

theorem padding_ne:padding≠canonical:=separate (show out≠src by decide) _

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 16384 in
theorem before_count:∃K D : ℕ,∀{w : ℕ} (c : Circuit w),let x:=Fields.word (File.write c)
    ∃t≤K*(x.1+w+1)^D,let S:=run prepare.machine (prepare.initial x) t
      prepare.stopped S ∧ S.head canonical=0 ∧ S.tape canonical=RawWriter.sourceCell (Fields.word (File.write (dense c))) ∧
        S.head padding=0 ∧ S.tape padding=RawWriter.sourceCell (Fields.word (List.replicate (w+1) false)):=by
  obtain ⟨k,d,left⟩:=initialized
  obtain ⟨p,e,right⟩:=CompactOutput.physical
  have poly:PolyBound (fun n=>k*(n+1)^d+1+p*(n+1)^e):=
    (((PolyBound.constant k).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow d)).add (PolyBound.constant 1)).add
      ((PolyBound.constant p).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e))
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro w c
  let x:=Fields.word (File.write c)
  obtain ⟨n,hn,halt,padHead,padTape,srcHead,srcTape⟩:=left c
  obtain ⟨u,hu,stop,home,file⟩:=right c
  obtain ⟨t,ht,done,ports,saved⟩:=Preparation.postcall blankMachine CompactOutput.transducer src x x n u halt srcHead
    (fun z j=>congrFun (congrFun srcTape z) j) stop
  obtain ⟨h,tape⟩:=ports CompactOutput.destination
  obtain ⟨a,b⟩:=saved out (by decide)
  have mon:x.1+1≤x.1+w+1:=by omega
  have clock:=hu.trans (Nat.mul_le_mul_left p (Nat.pow_le_pow_left mon e))
  refine ⟨t,(ht.trans (Nat.add_le_add (Nat.add_le_add_right hn 1) clock)).trans (cap (x.1+w)),
    done,h.trans home,tape.trans (funext (fun z=>funext (file z))),a.trans padHead,b.trans padTape⟩

end Paper7.CircuitLanguages.Relativized.CompactPad
#print axioms Paper7.CircuitLanguages.Relativized.CompactPad.before_count

