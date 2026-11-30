import Paper7.NativeDfsStateOriginal
import Paper7.NativeDfsFileOperations
import Paper7.NativeDfsFileCallback

namespace ETHSharpOuter.PhysicalGreedy
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.NativeDfsControl.Exchange.Controller

/-- One candidate, one incumbent, and a reusable context. No menu is part of the file format. -/
structure Bank where
  candidate : Word
  incumbentRank : Word
  incumbentCount : Word
  context : Word

def Bank.encode (s : Bank) : Word :=
  pair s.candidate (pair s.incumbentRank (pair s.incumbentCount s.context))

def Bank.request (s : Bank) : Word := pair s.candidate s.context

theorem request_printer :
    Prints (fun s : Bank => false :: s.encode) Bank.request := by
  have drop := dropOne (fun _ : Bank => false) Bank.encode
  have raw : Prints (fun s : Bank => false :: s.encode)
      (fun s => pair s.candidate (pair s.incumbentRank (pair s.incumbentCount s.context))) := drop
  exact raw.first.both raw.second.second.second

/-- The response really executes as a single file subroutine.
The postprocessor is required to be an ordinary polynomial printer. -/
theorem local_call (answer : Bank → Word) (next : Bank → Bank) (stop : Bank → Bool)
    (post : Prints (fun s => pair (answer s) (false :: s.encode))
      (fun s => stop s :: (next s).encode)) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∀ s t W,
      FileCall.Returns D d (Fields.word s.request) (Fields.word (answer s)) t W →
      let P := C*((false :: s.encode).length + (answer s).length + 1)^e
      ∃ u ≤ P+t, FileCall.Returns Z o
        (Fields.word (false::s.encode)) (Fields.word (stop s::(next s).encode)) u (P+W) := by
  exact callback request_printer post D d

theorem spent_mono {states : ℕ → Word} {T U : ℕ → ℕ} (n : ℕ)
    (bound : ∀ j<n,T j≤U j) : spent states T n ≤ spent states U n := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    simp only [spent,List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    apply Nat.add_le_add (ih (fun j hj => bound j (by omega)))
    have h := bound n (by omega)
    unfold fee callPrice
    omega

theorem full_loop (answer : Bank → Word) (next : Bank → Bank) (stop : Bank → Bool)
    (post : Prints (fun s => pair (answer s) (false :: s.encode))
      (fun s => stop s :: (next s).encode)) (D : Decider) (d : Fin D.k) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e K h : ℕ,
      ∀ n (xs : ℕ → Bank) (t W : ℕ → ℕ) (bit : ℕ → Bool),
      bit 0 = false → bit n = true →
      (∀ j<n, bit j = false ∧ bit (j+1) = stop (xs j) ∧ xs (j+1) = next (xs j) ∧
        FileCall.Returns D d (Fields.word (xs j).request) (Fields.word (answer (xs j))) (t j) (W j)) →
      let states := fun j => (xs j).encode
      let p := fun j => C*((false :: states j).length + (answer (xs j)).length + 1)^e
      let fixed := K*((states 0).length+(states n).length+1)^h
      ∃ u ≤ fixed + spent states (fun j => p j+t j) n,
        FileCall.Returns Z o (Fields.word (states 0)) (Fields.word (states n)) u
          (max fixed (spaceAt states (fun j => p j+W j) n)) := by
  obtain ⟨A,a,C,e,step_⟩ := local_call answer next stop post D d
  obtain ⟨Z,o,K,h,outer⟩ := original A a
  refine ⟨Z,o,C,e,K,h,?_⟩
  intro n xs t W bit h0 hn legal
  let states := fun j => (xs j).encode
  let p := fun j => C*((false :: states j).length + (answer (xs j)).length + 1)^e
  let boundT := fun j => p j+t j
  let boundW := fun j => p j+W j
  have atEach (j : ℕ) : j < n → ∃ u ≤ boundT j,
      FileCall.Returns A a (Fields.word (false::states j)) (Fields.word (bit (j+1)::states (j+1))) u (boundW j) := by
    intro hj
    obtain ⟨_,b,s,k⟩ := legal j hj
    have ret := step_ (xs j) (t j) (W j) k
    simpa only [states,b,s,p,boundT,boundW] using ret
  classical
  let T (j : ℕ) := if hj : j<n then (atEach j hj).choose else 0
  have runs : Runs A a n states T boundW bit := by
    refine ⟨h0,hn,?_⟩
    intro j hj
    refine ⟨(legal j hj).1,?_⟩
    simpa only [T,dif_pos hj] using (atEach j hj).choose_spec.2
  obtain ⟨u,hu,hout⟩ := outer n states T boundW bit runs
  refine ⟨u,?_,hout⟩
  apply hu.trans
  apply Nat.add_le_add_left
  apply spent_mono
  intro j hj
  simpa only [T,dif_pos hj] using (atEach j hj).choose_spec.1

#print axioms request_printer
#print axioms local_call
#print axioms full_loop
end ETHSharpOuter.PhysicalGreedy

