import IsolatedProduct
import TrackFullBank

/-! Discharge the earlier prepared tracked-bank boundary for the actual
left test-product callback. The only prepared auxiliary descriptor here
is the original test archive (selected masks and monomial incidence rows).
The bank is printed on the same measured ordinary run. -/
noncomputable section
namespace SharpETH.Compact.IsolatedProduct
open Paper7 NativeDfsControl NativeDfsControl.Files NativeDfsLeaf
open SharpETH.Compact.ActualTrack
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages

def Job.raw (a : Job) : List Bool :=
  pair (tally a.n) (pair (tally a.p) (pair (tally a.d) (pair (tally a.Y)
    (NativeDfsControl.Archive.book a.frames))))

theorem build_tracked : Computes Job.raw Job.source := by
  let r := copy Job.raw
  let n := r.first
  let p := r.second.first
  let d := r.second.second.first
  let Y := r.second.second.second.first
  let tests := r.second.second.second.second
  let params := fun a : Job => Params.mk a.p a.d a.Y
  have request : Prints Job.raw (fun a=>(params a).file) := p.both (d.both Y)
  have bank : Computes Job.raw Job.bank :=
    request.computes.then_ (computes_bank.reindex params)
  exact n.computes.both (p.computes.both (d.successor.computes.both
    (tests.computes.both (p.computes.both (d.successor.computes.both (Y.successor.computes.both bank))))))

theorem executed_generated :
    ∃Z : Decider,∃o : Fin Z.k,∃K k : Nat,∀ a : Job,
      let P := K*(a.raw.length+1)^k
      ∃ t≤(2^qmax a+1)*P, FileCall.Returns Z o
        (Fields.word a.raw) (Fields.word a.out) t P := by
  obtain ⟨D,o,A,a_,one⟩ := build_tracked
  obtain ⟨E,e,B,b,two⟩ := executed
  let localCost := fun n : Nat => A*(n+1)^a_
  let continuation := fun n => B*(n+localCost n+1)^b
  have fee : PolyBound (fun n=>localCost n+1+continuation n) := by
    dsimp [localCost,continuation]
    repeat' first | exact PolyBound.identity | apply PolyBound.constant |
      apply PolyBound.add | apply PolyBound.mul | apply PolyBound.pow
  obtain ⟨K,k,pay⟩ := fee
  refine ⟨call D o E,Preparation.slot o e,K,k,?_⟩
  intro a
  let n := a.raw.length
  let P := localCost n
  let Q := B*(a.source.length+1)^b
  let q : Nat := 2^qmax a+1
  have small : P+1+continuation n≤K*(n+1)^k := pay n
  obtain ⟨t,ht,r1⟩ := one a
  obtain ⟨u,hu,r2⟩ := two a
  obtain ⟨z,hz,ok⟩ := FileCall.executed D o E e _ _ _ t u P Q r1 r2
  have len : a.source.length≤n+P :=
    (returned_length r1).trans (Nat.add_le_add_left ht _)
  have cost : Q≤continuation n :=
    Nat.mul_le_mul_left B (Nat.pow_le_pow_left (Nat.add_le_add_right len 1) b)
  have sum : P+1+Q≤K*(n+1)^k := (Nat.add_le_add_left cost _).trans small
  have u1 : u≤q*Q := hu
  have t1 : t+1≤q*(P+1) :=
    (Nat.succ_le_succ ht).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have time : z≤q*(K*(n+1)^k) := by
    have h := Nat.add_le_add t1 u1
    rw [←Nat.mul_add] at h
    exact hz.trans (h.trans (Nat.mul_le_mul_left q sum))
  have room : max P Q≤K*(n+1)^k := max_le (by omega) (by omega)
  exact ⟨z,time,space_mono ok room⟩

#print axioms build_tracked
#print axioms executed_generated
end SharpETH.Compact.IsolatedProduct
