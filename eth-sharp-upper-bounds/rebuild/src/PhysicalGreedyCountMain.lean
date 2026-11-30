import PhysicalGreedyCountRounds
open Paper7 Paper7.NativeDfsControl ETHSharpOuter.PhysicalGreedy
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsLeaf.MaskFile (mask size)
namespace ETHSharpOuter.PhysicalGreedy.Rounds

def lastCount (cw limit top : ℕ) (score : ℕ→ℕ→ℕ) : ℕ→Word
  | 0 => mask cw top
  | j+1 => mask cw (bestAfter (score j) top limit).2
set_option maxHeartbeats 1000000 in
/-- All 3n rounds are executed on one ordinary machine, using only the
current accepted stack. The only callback is the actual compact score kernel. -/
theorem counted_scored_rounds (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a B b C c K k : ℕ,
    ∀ (n rw cw limit top : ℕ) (cnf basis : Word) (score T W : ℕ → ℕ → ℕ),
    0<n → 0<limit → limit<2^rw → top<2^cw → (∀ j<3*n,∀ i<limit,score j i<2^cw) →
    (∀ j<3*n,∀ i<limit,
      FileCall.Returns D d
        (Fields.word (render rw cw limit (configured n rw cw limit top cnf basis score j).body (score j) top i).request)
        (Fields.word (mask cw (score j i))) (T j i) (W j i)) →
    let xs := configured n rw cw limit top cnf basis score
    let bank := fun j => render rw cw limit (xs j).body (score j) top limit
    let S := fun j i => (render rw cw limit (xs j).body (score j) top i).encode
    let p := fun j i => A*((false::S j i).length+cw+1)^a
    let r := fun j => B*((S j 0).length+(S j limit).length+1)^b
    let ticks := fun j => r j + spent (S j) (fun i=>p j i+T j i) limit
    let rooms := fun j => max (r j) (spaceAt (S j) (fun i=>p j i+W j i) limit)
    let states := fun j => keepScore (lastCount cw limit top score j) (xs j)
    let frame_ := fun j => C*((false::states j).length+(bank j).encode.length+1)^c
    let boot := K*((states 0).length+(states (3*n)).length+1)^k
    ∃ u ≤ boot + spent states (fun j=>frame_ j+ticks j) (3*n),
      FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states (3*n))) u
        (max boot (spaceAt states (fun j=>frame_ j+rooms j) (3*n))) := by
  obtain ⟨I,i,A,a,B,b,inner⟩ := actual_ranked_loop D d
  obtain ⟨Z,o,C,c,K,k,outer⟩ := counted_fixed_rounds I i
  refine ⟨Z,o,A,a,B,b,C,c,K,k,?_⟩
  intro n rw cw limit top cnf basis score T W hn hp fit cap small ready
  let xs := configured n rw cw limit top cnf basis score
  let bank := fun j => render rw cw limit (xs j).body (score j) top limit
  let S := fun j i => (render rw cw limit (xs j).body (score j) top i).encode
  let p := fun j i => A*((false::S j i).length+cw+1)^a
  let r := fun j => B*((S j 0).length+(S j limit).length+1)^b
  let ticks := fun j => r j + spent (S j) (fun i=>p j i+T j i) limit
  let rooms := fun j => max (r j) (spaceAt (S j) (fun i=>p j i+W j i) limit)
  have per (j : ℕ) (hj : j<3*n) : ∃ u≤ticks j,
      FileCall.Returns I i (Fields.word (xs j).seed.encode) (Fields.word (bank j).encode) u (rooms j) :=
    inner rw cw limit top (xs j).body (score j) (T j) (W j) hp fit cap (small j hj) (ready j hj)
  classical
  let t (j : ℕ) := if h : j<3*n then (per j h).choose else 0
  have calls (j : ℕ) (hj : j<3*n) : FileCall.Returns I i
      (Fields.word (xs j).seed.encode) (Fields.word (bank j).encode) (t j) (rooms j) := by
    simpa only [t,dif_pos hj] using (per j hj).choose_spec.2
  have exact_ (j : ℕ) (hj : j<3*n) : xs (j+1) =
      { xs j with fuel := tally (3*n-(j+1)), accepted := pair (bank j).incumbentRank (xs j).accepted } := rfl
  obtain ⟨u,hu,ret⟩ := outer n xs bank (lastCount cw limit top score) t rooms hn (fun _ _=>rfl) (fun _ _=>rfl) exact_ calls
  refine ⟨u,hu.trans (Nat.add_le_add_left (spent_mono _ ?_) _),ret⟩
  intro j hj
  have q : t j ≤ ticks j := by simpa only [t,dif_pos hj] using (per j hj).choose_spec.1
  apply Nat.add_le_add_left q

#print axioms counted_scored_rounds
end ETHSharpOuter.PhysicalGreedy.Rounds



