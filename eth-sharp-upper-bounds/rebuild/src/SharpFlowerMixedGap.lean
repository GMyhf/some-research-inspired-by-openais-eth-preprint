import SharpFlowerFirstMin
import Paper7.NativeDfsFiniteDispatch

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)

variable {k : ℕ}
abbrev Mixed (k : ℕ) := Σ i : Fin (k+1), Entry i.val

def mixedInput (x : Mixed k) : Word := x.2.input
def mixedResult (k : ℕ) (x : Mixed k) : Word := x.2.result k

theorem tag_printer :
    Prints (mixedInput (k:=k)) (fun x => Fields.unary x.1.val ++ mixedInput x) := by
  let src := mixedInput (k:=k)
  have cand : Prints src (fun x => x.2.cand.input) := fst_ _ _
  have q : Prints src (fun x : Mixed k => frame x.2.cand.q.H x.2.cand.q.target x.2.cand.q.w 0 x.2.cand.q.rows) := cand.second
  have raw : Prints src (fun x : Mixed k => pair (bits x.2.cand.q.H)
      (pair (tally x.2.cand.q.target) (pair (mask x.2.cand.q.w 0) (records x.2.cand.q.rows)))) := q
  let vals := fun x : Mixed k => (![x.2.cand.q.target,x.2.cand.q.H.card] : Fin 2 → ℕ)
  have ps (j : Fin 2) : Prints src (fun x => tally (vals x j)) := by
    fin_cases j
    · exact raw.second.first
    · exact raw.first.then_ (actual_card (fun x : Mixed k=>x.2.cand.q.H))
  have gap : Prints src (fun x => tally x.1.val) := by
    apply (Files.term src (by decide : 2≤252) vals ps ((Term.var 0).minus (.var 1))).congr
    intro x
    simpa [vals,Term.minus,Term.eval,Bin.eval] using congrArg tally x.2.cand.gap
  have tag := gap.append (constant src [false])
  exact tag.append (copy src)

/-- One ordinary updater for all gaps. The tag is computed from the actual
target field and the popcount of the occupied mask, not provided by the caller. -/
theorem computed_gap_dispatch (rs : Fin (k+1) → Routine) :
    ∃ Z : Routine, ∃ A a B b : ℕ, ∀ x : Mixed k, ∀ t W,
      (rs x.1).takes x.2.input (mixedResult k x) t W →
      let P := A*(x.2.input.length+1)^a
      let Q := B*(x.2.input.length+1)^b
      ∃ u≤P+1+Q+t, Z.takes x.2.input (mixedResult k x) u (max P (Q+W)) := by
  obtain ⟨R,B,b,route⟩ := tagged (rs 0) rs
  obtain ⟨D,o,A,a,prep⟩ := forward (tag_printer (k:=k)) R.device R.out
  refine ⟨⟨D,o⟩,A,a,B,b,?_⟩
  intro x t W h
  obtain ⟨v,hv,ret⟩ := route x.1 x.2.input (mixedResult k x) t W h
  obtain ⟨u,hu,ans⟩ := prep x (Fields.word (mixedResult k x)) v _ ret
  exact ⟨u,by dsimp only [mixedInput] at hu; omega,ans⟩

/-- All selected branches are the real first-min machines. In particular
the fixed mixed machine accepts consecutive candidates with different gaps. -/
theorem actual_mixed_first_min (k : ℕ) :
    ∃ Z : Routine, ∃ A a B b : ℕ, ∃ time space : Mixed k → ℕ,
      ∀ x : Mixed k,
      let P := A*(x.2.input.length+1)^a
      let Q := B*(x.2.input.length+1)^b
      ∃ u≤P+1+Q+time x, Z.takes x.2.input (mixedResult k x) u (max P (Q+space x)) := by
  classical
  have runs (i : Fin (k+1)) :
      ∃ D : Decider, ∃ o : Fin D.k, ∀ x : Entry i.val, ∃ t W,
        FileCall.Returns D o (Fields.word x.input) (Fields.word (x.result k)) t W := by
    obtain ⟨D,o,A,a,K,b,C,c,U,e,go⟩ := actual_first_min k i.val
    exact ⟨D,o,fun x => by obtain ⟨t,_,ret⟩ := go x; exact ⟨t,_,ret⟩⟩
  choose D o ret using runs
  let rs (i : Fin (k+1)) : Routine := ⟨D i,o i⟩
  have call (x : Mixed k) : ∃ t W, (rs x.1).takes x.2.input (mixedResult k x) t W := ret x.1 x.2
  choose time space good using call
  obtain ⟨Z,A,a,B,b,route⟩ := computed_gap_dispatch rs
  exact ⟨Z,A,a,B,b,time,space,fun x => route x _ _ (good x)⟩

#print axioms computed_gap_dispatch
#print axioms actual_mixed_first_min
end ETHSharpOuter.SparseDfs.Flower


