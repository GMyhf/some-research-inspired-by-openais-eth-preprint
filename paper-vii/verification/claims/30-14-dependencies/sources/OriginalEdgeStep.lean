import OriginalEdgeLoop
import Paper7.NativeDfsFileTerms

/-! Real native continuation, including unary counter bump, bound test,
and concatenation. Its only graph data inputs are measured edge count
and the indexed row routine on the same retained original bytes. -/
namespace Paper7.DiagonalCompose.GeometryRootABI
open NativeDfsActive NativeDfsActive.Direct NativeDfsControl.Files
open NativePhysicalSlots.File NativeGraphTrial
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

theorem step_printer {A : Type u} (raw : A → Word) (h : A → Problem)
    (edgeCount : Prints raw (fun x => tally (h x).g.E))
    (oneRow : Prints (request raw) (fun a : At h =>
      edgeRow (endpoints (h a.1).g.x (h a.1).g.y) (h a.1).g.Y (h a.1).g.X a.2.val)) :
    Prints (fun a : At h => false :: loopState (raw a.1) (h a.1).g a.2.val)
      (fun a : At h => decide ((a.2.val+1)=(h a.1).g.E) ::
        loopState (raw a.1) (h a.1).g (a.2.val+1)) := by
  let live := fun a : At h => loopState (raw a.1) (h a.1).g a.2.val
  have recover : Prints (fun a : At h => false :: live a) live :=
    dropOne (fun _ => false) live
  have rawFile : Prints live (fun a : At h => raw a.1) := (copy live).first.first
  have atFile : Prints live (fun a : At h => tally a.2.val) := (copy live).first.second
  have countFile : Prints live (fun a : At h => tally (h a.1).g.E) :=
    rawFile.then_ (edgeCount.reindex fun a : At h => a.1)
  have tmp := (copy live).first.then_ oneRow
  have previous : Prints live (fun a : At h => partialEdges (h a.1).g a.2.val) :=
    (copy live).second
  have nextBytes := (rawFile.both atFile.successor).both (previous.append tmp)
  have framed : Prints live (fun a : At h => loopState (raw a.1) (h a.1).g (a.2.val+1)) :=
    nextBytes.congr (fun a => by rw [loopState, partial_succ])
  let nums := fun a : At h => ![(h a.1).g.E, a.2.val+1]
  have numeric (i : Fin 2) : Prints live (fun a => tally (nums a i)) := by
    fin_cases i
    · exact countFile
    · exact atFile.successor
  let diff : Term 2 := (Term.var 0).minus (Term.var 1)
  have remaining : Prints live (fun a : At h => tally ((h a.1).g.E-(a.2.val+1))) :=
    term live (by decide : 2≤252) nums numeric diff
  apply recover.then_
  apply (remaining.ifEmpty (framed.tag true) (framed.tag false)).congr
  intro a
  have hb := Nat.succ_le_of_lt a.2.isLt
  by_cases eq : a.2.val + 1 = (h a.1).g.E
  · simp [tally, eq]
  · have nonzero : (h a.1).g.E - (a.2.val+1) ≠ 0 := by omega
    simp [tally, eq, nonzero]

open NativeDfsExtension.Leaf.Product NativeMoment
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open NativeDfsControl.Exchange.Controller

theorem state_size (raw : Word) (g : OriginalGraph) (j : Nat) :
    (loopState raw g j).length =
      2*(2*raw.length+j+1)+j*(g.V.size+g.H.size+2)+1 := by
  have width : (partialEdges g j).length = j*(g.V.size+g.H.size+2) :=
    blocks_length _ _ _ (fun i => edge_length _ _ _ i)
  simp only [loopState, pair_size, tally, List.length_replicate, width]

/-- The concrete continuation and controller run together. The stop flag
and row concatenation are actually computed; no separate recurrence of
correct bytes or timing is given as a premise. -/
theorem measured_row_run {A : Type u} (raw : A → Word) (h : A → Problem)
    (edgeCount : Prints raw (fun x => tally (h x).g.E))
    (oneRow : Prints (request raw) (fun a : At h =>
      edgeRow (endpoints (h a.1).g.x (h a.1).g.y) (h a.1).g.Y (h a.1).g.X a.2.val)) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ B b C e : Nat, ∀ x, 0 < (h x).g.E →
      let g := (h x).g
      let L := (loopState (raw x) g g.E).length
      let T := B*(L+2)^b
      let P := C*(L+1)^e
      ∃ u ≤ P+g.E*(116*(L+1)+28*T), NativeDfsControl.FileCall.Returns Z o
        (Fields.word (pair (pair (raw x) []) []))
        (Fields.word (pair (pair (raw x) (tally g.E)) (rawEdges g.x g.y g.Y g.X)))
        u (P+16*T) := by
  obtain ⟨D,d,B,b,step⟩ := (step_printer raw h edgeCount oneRow).returns
  obtain ⟨Z,o,C,e,runs⟩ := physical_loop D d
  refine ⟨Z,o,B,b,C,e,?_⟩
  intro x pos
  let g := (h x).g
  let L := (loopState (raw x) g g.E).length
  let T := B*(L+2)^b
  have larger (j : Nat) (hj : j ≤ g.E) : (loopState (raw x) g j).length ≤ L := by
    dsimp only [L]
    rw [state_size, state_size]
    have mul := Nat.mul_le_mul_right (g.V.size+g.H.size+2) hj
    omega
  refine runs (raw x) g L T T pos larger ?_
  intro j hj
  let a : At h := ⟨x,⟨j,hj⟩⟩
  obtain ⟨t,ht,go⟩ := step a
  have argSize : (false :: loopState (raw x) g j).length+1 ≤ L+2 := by
    have sz := larger j (Nat.le_of_lt hj)
    simpa only [List.length_cons, Nat.add_assoc] using Nat.add_le_add_right sz 2
  have tBound : t ≤ T :=
    ht.trans (Nat.mul_le_mul_left B (Nat.pow_le_pow_left argSize b))
  exact ⟨t,tBound,space_mono go tBound⟩

#print axioms step_printer
#print axioms state_size
#print axioms measured_row_run
end Paper7.DiagonalCompose.GeometryRootABI
