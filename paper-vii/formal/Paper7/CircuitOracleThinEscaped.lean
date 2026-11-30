import Paper7.CircuitLanguageScratchMap
import Paper7.CircuitOracleCountDriver

/-! A fixed binary counter transducer physically frames every emitted
bit in a record. The original arithmetic, source cursor and counter
heads take the same path. A pre-existing output prefix is preserved,
so successive records share one ordinary tape. -/
namespace Paper7.CircuitLanguages.Relativized.Counter.Escaped
open Preparation.Scratch.Map Streams

def mark (dest : Fin p) (b : Option Bool) : Edit r p := ⟨dest,.stay,fun _=>.stay,b.map (fun _=>true)⟩
def code (c : Code r p) : Code r (p+p) :=
  ⟨c.first.castAdd p,c.accepting.castAdd p,fun pc s=>Fin.addCases (fun i=>match c.fetch i s with
    | .move e=>.move (mark (Fin.natAdd p i) e.emit) | _=>.stop)
    (fun i=>route (Fin.castAdd p) (c.fetch i s)) pc⟩
def piece (P : Piece r) := Piece.ofCode (code P.code)
def frame (l : Word) (s : State r p) : State r (p+p) :=
  ⟨s.pc.castAdd p,s.input,s.counter,(l++pairs s.reversed.reverse).reverse⟩
def data (l : Word) (s : Data r) : Data r := {s with word:=l++pairs s.word}

theorem first (c : Code r p) (i : Fin p) (s : Snap r) :
    (code c).fetch (i.castAdd p) s=(match c.fetch i s with
      | .move e=>.move (mark (Fin.natAdd p i) e.emit) | _=>.stop) := by simp [code]

theorem next (c : Code r p) (i : Fin p) (s : Snap r) :
    (code c).fetch (Fin.natAdd p i) s=route (Fin.castAdd p) (c.fetch i s) := by simp only [code,Fin.addCases_right]

theorem twice (c : Code r p) (local_ : Local c) (l : Word) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) :
    tick (code c) x A (tick (code c) x A (frame l s))=frame l (tick c x A s) := by
  have view : snapshot x (frame l s)=snapshot x s := rfl
  cases op:c.fetch s.pc (snapshot x s) with
  | stop=>
    have halt : (code c).fetch (frame l s).pc (snapshot x (frame l s))=.stop := (first c s.pc _).trans (by rw [view,op])
    simp only [tick,halt,op]
  | ask no yes=>exact (local_ s.pc (snapshot x s) no yes op).elim
  | move e=>
    have hit : (code c).fetch (frame l s).pc (snapshot x (frame l s))=.move (mark (Fin.natAdd p s.pc) e.emit) :=
      (first c s.pc _).trans (by rw [view,op])
    let m:=edit (frame l s) (mark (Fin.natAdd p s.pc) e.emit)
    have seen : snapshot x m=snapshot x s := by
      simp [m,edit,frame,mark,snapshot,Move.int,Move.nat,Move.code,WordSimulation.MultiTape.displacement]
    have commit : (code c).fetch m.pc (snapshot x m)=route (Fin.castAdd p) (.move e) :=
      (next c s.pc _).trans (by rw [seen,op])
    rw [show tick (code c) x A (frame l s)=m by rw [tick,hit],tick,commit,tick,op]
    cases b:e.emit <;> simp [m,edit,route,frame,mark,emit,b,Move.int,Move.nat,Move.code,WordSimulation.MultiTape.displacement,pairs,
      List.flatMap_append]

theorem trace (c : Code r p) (local_ : Local c) (l : Word) (x : ReductionLanguages.Input) (A : Word→Bool) (s : State r p) (n : ℕ) :
    steps (code c) x A (frame l s) (2*n)=frame l (steps c x A s n) := by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [Nat.mul_succ,steps,steps,ih,twice c local_,steps]

theorem runs (P : Piece r) (local_ : Local P.code) (l : Word) {x : ReductionLanguages.Input} {A : Word→Bool}
    {s t : Data r} {n : ℕ} (paid : Runs P x A s t n) :
    Runs (piece P) x A (data l s) (data l t) (2*n) := by
  obtain ⟨q,u,le,run_,halt⟩:=paid
  have pos (s : Data r) (q : Fin P.phases) : frame l (s.atPC q)=(data l s).atPC (q.castAdd P.phases) := by
    simp [frame,data,Data.atPC]
  have shadow:=trace P.code local_ l x A (s.atPC P.code.first) u
  rw [run_,pos,pos] at shadow
  refine ⟨q.castAdd P.phases,2*u,Nat.mul_le_mul_left 2 le,shadow,?_⟩
  change (code P.code).fetch (q.castAdd P.phases) (snapshot x ((data l t).atPC _))=.stop
  rw [first,show snapshot x ((data l t).atPC (q.castAdd P.phases))=snapshot x (t.atPC q) from rfl,halt]

end Paper7.CircuitLanguages.Relativized.Counter.Escaped
#print axioms Paper7.CircuitLanguages.Relativized.Counter.Escaped.runs
