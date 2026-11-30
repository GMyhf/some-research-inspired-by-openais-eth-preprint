import NativeModePadDescriptorCollector
import T2LeftNeutralPad
import Paper7.NativeDfsOriginalIncidences

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NeutralPadding
open Paper7 NativeDfsActive NativeDfsControl.Files
open NativeBucket.Width.NativeModeMetadata
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

/-- Measured original width and edge count already include only live wires.
This printer adds the physical pad count and produces both D1 archive
dimensions, using the exact width formula used by the checker. -/
theorem padded_archive_dimensions {X : Type} (src : X → List Bool)
    (a : X → Padded)
    (J : Prints src (fun x=>tally (a x).a.m.a.J))
    (E : Prints src (fun x=>tally (a x).a.graph.E))
    (N : Prints src (fun x=>tally (a x).padding)) :
    Prints src (fun x=>pair
      (tally ((a x).graph.V+(a x).graph.H)) (tally (a x).graph.width)) := by
  let ns := fun x : X => ![(a x).a.m.a.J,(a x).a.graph.E,(a x).padding]
  have flags (i : Fin 3) : Prints src (fun x=>tally (ns x i)) := by
    fin_cases i
    · exact J
    · exact E
    · exact N
  let w : Term 3 := (.var 0 : Term 3).plus (.var 2)
  let e : Term 3 := (.var 1 : Term 3).plus (.var 2)
  let c := w.plus w
  let b := (((Term.constant 7 : Term 3).times c).plus ((Term.constant 24).times e)).plus (.constant 1)
  apply ((term src (by decide : 3≤252) ns flags c).both
    (term src (by decide : 3≤252) ns flags b)).congr
  intro x
  rfl

/-- No verifier constants s or delta are serialized: only five header
values and the two physically rendered byte streams. -/
theorem padded_raw_from_printers {X : Type} (src : X → List Bool)
    (a : X → Padded) (raw : X → History.Raw.Input)
    (same : ∀ x, (raw x).g=(a x).graph)
    (J : Prints src (fun x=>tally (a x).a.m.a.J))
    (E : Prints src (fun x=>tally (a x).a.graph.E))
    (N : Prints src (fun x=>tally (a x).padding))
    (p : Prints src (fun x=>tally (a x).a.p))
    (ell : Prints src (fun x=>tally ((a x).a.d+1)))
    (geo : Computes src (fun x=>(a x).graph.graph.raw))
    (desc : Computes src (fun x=>(a x).descriptor)) :
    Computes src (fun x=>(raw x).source) := by
  let ns := fun x : X => ![(a x).a.m.a.J,(a x).a.graph.E,(a x).padding]
  have flags (i : Fin 3) : Prints src (fun x=>tally (ns x i)) := by
    fin_cases i
    · exact J
    · exact E
    · exact N
  have j := term src (by decide : 3≤252) ns flags ((.var 0 : Term 3).plus (.var 2))
  have ne := term src (by decide : 3≤252) ns flags ((.var 1 : Term 3).plus (.var 2))
  have head (i : Fin 5) : Prints src (fun x=>tally ((raw x).numbers i)) := by
    fin_cases i
    · exact ne.congr (fun x=>by change tally (ns x 1 + ns x 2) = tally (raw x).g.E; rw [same x]; rfl)
    · exact j.congr (fun x=>by change tally (ns x 0 + ns x 2) = tally (raw x).g.V; rw [same x]; rfl)
    · exact j.congr (fun x=>by change tally (ns x 0 + ns x 2) = tally (raw x).g.H; rw [same x]; rfl)
    · exact p.congr (fun x=>by change tally (a x).a.p = tally (raw x).g.p; rw [same x]; rfl)
    · exact ell.congr (fun x=>by change tally ((a x).a.d+1) = tally (raw x).g.ell; rw [same x]; rfl)
  apply ((tuple_written src (fun x=>(raw x).numbers) head).computes.both (geo.both desc)).congr
  intro x
  unfold History.Raw.Input.source History.Raw.Input.payload
  rw [same x]
  rfl

#print axioms padded_archive_dimensions
#print axioms padded_raw_from_printers
end SharpETH.Compact.NeutralPadding
