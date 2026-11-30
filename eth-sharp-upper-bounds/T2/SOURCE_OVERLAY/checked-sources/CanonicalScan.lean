import CanonicalRowsNormalize
import Paper7.NativeDfsFileAlgebra

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.WordSimulation.MultiTape
open Paper7.ReductionLanguages
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Relativized Paper7.CircuitLanguages.Preparation
set_option maxHeartbeats 1000000

/-- True finite scanner: each present bit advances exactly once and may emit
at most one bit. Blank outside the declared word halts without emitting. -/
structure Scan where
  initial : Mode
  next : Mode → Bool → Mode × Option Bool

def Scan.drv (A : Scan) : Cursors.Driver Mode (Option Bool) (Option Bool) 2 1 2 :=
  { rowDriver with transition := fun q x => match x 0 with
    | none => ⟨.done, fun _ => 1, none⟩
    | some b => ⟨(A.next q b).1, fun _ => 2, (A.next q b).2.map some⟩ }

def Scan.tm (A : Scan) := Cursors.haltMachine A.drv rowStop

def Scan.cfg (A : Scan) (bits : Word) (pos : Nat) (q : Mode) (out : Word) : Config 2 2 2 :=
  Cursors.frame A.drv (tape bits) ⟨q, fun _ => pos, out.map some⟩

theorem Scan.one (A : Scan) (p s out : Word) (b : Bool) (q : Mode) (hq : q ≠ .done) :
    Paper7.WordSimulation.MultiTape.step A.tm (A.cfg (p++b::s) p.length q out) =
      A.cfg (p++b::s) (p.length+1) (A.next q b).1 (out++(A.next q b).2.toList) := by
  have seen : (fun i : Fin 1 => tape (p++b::s) i p.length) = fun _ => some b := by
    funext i
    simp [tape]
  have live : rowStop q (fun i : Fin 1 => tape (p++b::s) i p.length) = false := by
    cases q <;> simp_all [rowStop]
  unfold Scan.tm Scan.cfg
  rw [Cursors.active_one _ _ _ _ live,seen]
  cases h : (A.next q b).2 <;>
    simp [Scan.drv,Cursors.advance,displacement,h]

theorem Scan.on_blank (A : Scan) (p out : Word) (q : Mode) (hq : q ≠ .done) :
    Paper7.WordSimulation.MultiTape.step A.tm (A.cfg p p.length q out) =
      A.cfg p p.length .done out := by
  have seen : (fun i : Fin 1 => tape p i p.length) = fun _ => none := by
    funext i
    simp [tape]
  have live : rowStop q (fun i : Fin 1 => tape p i p.length) = false := by
    cases q <;> simp_all [rowStop]
  unfold Scan.tm Scan.cfg
  rw [Cursors.active_one _ _ _ _ live,seen]
  simp [Scan.drv,Cursors.advance,displacement]

def Scan.result (A : Scan) (q : Mode) (w : Word) : Word :=
  if q = .done then [] else
  match w with
  | [] => []
  | b::w => (A.next q b).2.toList ++ A.result (A.next q b).1 w

theorem Scan.total (A : Scan) (s p out : Word) (q : Mode) :
    ∃ t ≤ s.length+1, ∃ pos, (A.result q s).length ≤ s.length ∧
      Paper7.WordSimulation.MultiTape.run A.tm (A.cfg (p++s) p.length q out) t =
        A.cfg (p++s) pos .done (out ++ A.result q s) := by
  induction s generalizing p out q with
  | nil =>
    by_cases h : q = .done
    · subst q
      exact ⟨0,by simp,p.length,by simp [Scan.result],by simp [Scan.result,Paper7.WordSimulation.MultiTape.run]⟩
    · refine ⟨1,by simp,p.length,by simp [Scan.result,h],?_⟩
      simpa [Scan.result,h,Paper7.WordSimulation.MultiTape.run] using A.on_blank p out q h
  | cons b s ih =>
    by_cases h : q = .done
    · subst q
      exact ⟨0,by simp,p.length,by simp [Scan.result],by simp [Scan.result,Paper7.WordSimulation.MultiTape.run]⟩
    · let appendBit := (A.next q b).2.toList
      obtain ⟨t,ht,pos,hs,run⟩ := ih (p++[b]) (out++appendBit) (A.next q b).1
      have e : (p++[b])++s = p++b::s := by simp
      have l : (p++[b]).length = p.length+1 := by simp
      have max1 : appendBit.length ≤ 1 := by
        cases hx : (A.next q b).2 <;> simp [appendBit,hx]
      have data : A.result q (b::s)=appendBit++A.result (A.next q b).1 s := by simp [Scan.result,h,appendBit]
      refine ⟨1+t,by simp only [List.length_cons];omega,pos,?_,?_⟩
      · rw [data,List.length_append,List.length_cons]; omega
      · rw [Paper7.WordSimulation.MultiTape.RecordSource.Printer.run_add,
          show Paper7.WordSimulation.MultiTape.run A.tm (A.cfg (p++b::s) p.length q out) 1 =
                Paper7.WordSimulation.MultiTape.step A.tm (A.cfg (p++b::s) p.length q out) from rfl,
          A.one _ _ _ _ _ h,data,←List.append_assoc]
        simpa only [e,l,appendBit] using run

#print axioms Scan.one
#print axioms Scan.total
end SharpUpper.Canonical.Physical.CPCursor
