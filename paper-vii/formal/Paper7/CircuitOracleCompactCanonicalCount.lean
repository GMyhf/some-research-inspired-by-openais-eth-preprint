import Paper7.CircuitOracleCircuitBatchCost
import Paper7.OracleOutputHome

namespace Paper7.CircuitLanguages.Relativized.CompactCount
open WordSimulation.MultiTape Counter Probes Gates ReductionLanguages

def normalized (a : Exponent):=OutputHome.machine (CircuitCount.machine a) (CircuitCount.result a)

theorem compact (a : Exponent):∃K D,∀(r : Raw→Bool) {u : ℕ} (c : Circuit u),u≤(File.write c).length→
    let A:=(CircuitScheme.scheme a.ticks).oracle r;let x:=Fields.word (File.write c);let M:=normalized a
    ∃t≤K*(x.1+1)^D*2^(a.ticks u),let S:=M.execute A 0 (M.initial x) t
      M.command S=.halt ∧ S.head (CircuitCount.result a)=0 ∧
      S.tape (CircuitCount.result a)=RawWriter.sourceCell (Fields.word (CircuitEncoding.Code.field (u+1) (Nat.card (Coordinates.Accept c A)))):=by
  obtain ⟨p,e,first⟩:=CircuitCount.original a
  have poly:PolyBound (fun n=>p*(n+1)^e+n+1+3):=
    ((((PolyBound.constant p).mul ((PolyBound.identity.add (PolyBound.constant 1)).pow e)).add PolyBound.identity).add
      (PolyBound.constant 1)).add (PolyBound.constant 3)
  obtain ⟨K,D,cap⟩:=poly
  refine ⟨K,D,?_⟩;intro r u c bounded
  let A:=(CircuitScheme.scheme a.ticks).oracle r
  let x:=Fields.word (File.write c)
  let ys:=CircuitEncoding.Code.field (u+1) (Nat.card (Coordinates.Accept c A))
  let E:=2^(a.ticks u)
  obtain ⟨t,ht,halt,head,cells,_⟩:=first r c bounded
  have length_:ys.length=u+1:=CircuitEncoding.Code.field_length ..
  obtain ⟨τ,limit,done,home,tapes⟩:=OutputHome.rewound (CircuitCount.machine a) (CircuitCount.result a) A x t ys halt
    (by rw [length_,Nat.cast_add,Nat.cast_one];exact head) cells
  have u_:u≤x.1:=bounded
  have extra:u+1+3≤(x.1+1+3)*E:=le_trans (show u+1+3≤x.1+1+3 by omega) (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (x.1+1+3) (show 1≤E from Nat.one_le_two_pow))
  have total:τ≤(p*(x.1+1)^e+x.1+1+3)*E:=by
    rw [length_] at limit
    rw [show p*(x.1+1)^e+x.1+1+3=p*(x.1+1)^e+(x.1+1+3) by omega,Nat.add_mul]
    change t≤p*(x.1+1)^e*E at ht;omega
  exact ⟨τ,total.trans (Nat.mul_le_mul_right E (cap x.1)),done,home,(congrFun tapes (CircuitCount.result a)).trans (funext (fun z=>funext (cells z)))⟩

end Paper7.CircuitLanguages.Relativized.CompactCount
#print axioms Paper7.CircuitLanguages.Relativized.CompactCount.compact


