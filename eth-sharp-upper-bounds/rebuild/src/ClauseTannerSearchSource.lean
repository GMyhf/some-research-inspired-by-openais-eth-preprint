import ClauseTannerDecode
import ClauseTannerLaunch
import ClauseTannerFirstRank

namespace SharpETH.GeneralSender.ClauseBank
open Paper7 NativeDfsControl Files CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsLeaf.MaskFile (mask)
open Paper7.NativeDfsControl.Exchange.Controller
open ETHSharpOuter.PhysicalGreedy
open ETHSharpOuter.BinaryLocal

structure SearchSource (α : Type) where
  src : α → Word
  dataFields : α → Nat × Word
  test : α → Nat → Bool
  winner : α → Nat
  hit : ∀ s,rankedFind (test s) (2^(dataFields s).1) 0=some (winner s)
  boot : Prints src (fun s=>(rankSeed (dataFields s)).encode)

def SearchSource.limit {α} (a : SearchSource α) (s : α) := 2^(a.dataFields s).1
def SearchSource.rw {α} (a : SearchSource α) (s : α) := (a.dataFields s).1+1
def SearchSource.state {α} (a : SearchSource α) (s : α) (j : Nat) :=
  render (a.rw s) 2 (a.limit s) (a.dataFields s).2 (acceptScore (a.test s)) 2 j
def SearchSource.endBank {α} (a : SearchSource α) (s : α) :=
  searchEnd (a.rw s) (a.limit s) (a.winner s) (a.dataFields s).2
def SearchSource.finalRank {α} (a : SearchSource α) (s : α) : FinishedRank :=
  ⟨(a.dataFields s).1,a.winner s,by
    have h := (ranked_hit (a.test s) (a.limit s) 0 (a.winner s) (a.hit s)).2.1
    simpa using h⟩

set_option maxHeartbeats 4000000 in
/-- Exact native source/launch/selection/readout composition. The visible
source bits are only src, while the pure winning rank is a proof index.
The remaining point predicate is an actual machine with FileCall evidence. -/
theorem actual_search_from_source {α : Type} (a : SearchSource α) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A b C e K h L v : Nat,
      ∀ (s : α) (T W : Nat→Nat),
      (∀ j<a.limit s,FileCall.Returns D d (Fields.word (a.state s j).request)
        (Fields.word (mask 2 (acceptScore (a.test s) j))) (T j) (W j)) →
      let states := fun j=>(a.state s j).encode
      let setup := A*((a.src s).length+1)^b
      let p := fun j=>C*((false::states j).length+2+1)^e
      let fixed := K*((states 0).length+(states (a.limit s)).length+1)^h
      let retire := L*((a.endBank s).encode.length+1)^v
      ∃ u≤setup+1+fixed+spent states (fun j=>p j+T j) (a.limit s)+1+retire,
        FileCall.Returns Z o (Fields.word (a.src s)) (Fields.word (a.finalRank s).out) u
          (max (max setup (max fixed (spaceAt states (fun j=>p j+W j) (a.limit s)))) retire) := by
  obtain ⟨B,bslot,A,b,start⟩ := a.boot.computes
  obtain ⟨R,rslot,C,e,K,h,scan⟩ := actual_first_rank D d
  have read : Computes (fun s=>(a.endBank s).encode) (fun s=>(a.finalRank s).out) :=
    actual_bank_matrix a.endBank a.finalRank (fun _=>rfl)
  obtain ⟨F,fslot,L,v,ret⟩ := read
  let BR := call B bslot R
  let br := slot bslot rslot
  refine ⟨call BR br F,slot br fslot,A,b,C,e,K,h,L,v,?_⟩
  intro s T W actual
  have bootEq : (rankSeed (a.dataFields s)).encode=(a.state s 0).encode :=
    rank_seed_identity _ _ _
  obtain ⟨g,hg,first⟩ := start s
  change FileCall.Returns B bslot (Fields.word (a.src s)) (Fields.word (rankSeed (a.dataFields s)).encode)
    g (A*((a.src s).length+1)^b) at first
  rw [bootEq] at first
  have pos : 0<a.limit s := Nat.two_pow_pos _
  have cap : a.limit s<2^a.rw s := by
    unfold SearchSource.limit SearchSource.rw
    rw [pow_succ]
    have p := Nat.two_pow_pos (a.dataFields s).1
    omega
  obtain ⟨i,hi,mid⟩ := scan (a.rw s) (a.limit s) (a.dataFields s).2 (a.test s) T W
    (a.winner s) pos cap (a.hit s) actual
  obtain ⟨u,hu,through⟩ := FileCall.executed B bslot R rslot
    (Fields.word (a.src s)) (Fields.word (a.state s 0).encode) (Fields.word (a.endBank s).encode)
    g i (A*((a.src s).length+1)^b) _ first mid
  obtain ⟨j,hj,last_⟩ := ret s
  obtain ⟨z,hz,done⟩ := FileCall.executed BR br F fslot
    (Fields.word (a.src s)) (Fields.word (a.endBank s).encode) (Fields.word (a.finalRank s).out)
    u j _ _ through last_
  have time := Nat.add_le_add (Nat.add_le_add_right hu 1) hj
  have charge := Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_right hg 1) hi) 1
  refine ⟨z,hz.trans (time.trans ?_),done⟩
  exact (Nat.add_le_add_right charge _).trans (by simp only [SearchSource.state,Nat.add_assoc,le_refl])

#print axioms actual_search_from_source
end SharpETH.GeneralSender.ClauseBank








