import HighRankOrdinary
import HighStaticStart

namespace SharpETH.HighLaunch
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open SharpETH.Compact
set_option warningAsError true
set_option autoImplicit false

/-- Measured start appends precisely the packed width's zero mask and a
zero n+1-bit accumulator. The readout copies the final accumulator only. -/
theorem from_static_rows (D : Decider) (d : Fin D.k) :
    ∃ M : Decider, ∃ o : Fin M.k, ∃ B b A a C c : ℕ,
      ∀ (q : Query) (T W : ℕ),
      (∀ i : Fin (2^Width q), ∃ t≤T,
        FileCall.Returns D d (Fields.word (branchFor ⟨q,i⟩).request)
          (Fields.word (branchFor ⟨q,i⟩).answer) t W) →
      let P := B*(q.static.length+1)^b
      let R := A*(q.static.length+1)^a
      let Q := C*(q.static.length+q.n+Width q+1)^c
      ∃ u≤R+P+2^q.H.card*(P+28*T)+Q+2,
        FileCall.Returns M o (Fields.word q.static)
          (Fields.word (lowBits (q.n+1) q.sourceCount)) u (max R (max (P+16*W) Q)) := by
  obtain ⟨S,s,A,a,start⟩ := start_file.returns
  obtain ⟨L,l,B,b,loop⟩ := ordinary_branch_loop D d
  let finFile := fun q : Query => pair q.static (pair (packRank q (2^Width q))
            (lowBits (q.n+1) q.sourceCount))
  have finish : Prints finFile (fun q=>lowBits (q.n+1) q.sourceCount) :=
    (copy finFile).second.second
  obtain ⟨R,r,K,k,stop⟩ := finish.returns
  let Y := call S s L
  let y := slot s l
  let C := K * 6^k
  refine ⟨call Y y R,slot y r,B,b,A,a,C,k,?_⟩
  intro q T W run
  obtain ⟨p,hp,first⟩ := start q
  obtain ⟨u,hu,middle⟩ := loop q T W run
  obtain ⟨v,hv,toLoop⟩ := FileCall.executed S s L l _ _ _ _ _ _ _
    (space_mono first hp) middle
  obtain ⟨t,ht,done_⟩ := stop q
  have len : (finFile q).length+1≤6*(q.static.length+q.n+Width q+1) := by
    rw [show finFile q = q.state (2^Width q) by simp [finFile,Query.state,rankCount_total],state_length]
    omega
  have hl := Nat.mul_le_mul_left K (Nat.pow_le_pow_left len k)
  rw [Nat.mul_pow,←Nat.mul_assoc] at hl
  have cap : t≤C*(q.static.length+q.n+Width q+1)^k := ht.trans hl
  obtain ⟨w,hw,all⟩ := FileCall.executed Y y R r _ _ _ _ _ _ _ toLoop (space_mono done_ cap)
  refine ⟨w,by omega,?_⟩
  apply space_mono all
  exact le_of_eq (max_assoc ..)

#print axioms from_static_rows
end SharpETH.HighLaunch
