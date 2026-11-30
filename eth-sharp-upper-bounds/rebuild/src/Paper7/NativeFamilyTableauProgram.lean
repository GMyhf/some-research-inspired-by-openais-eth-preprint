import Paper7.NativeFamilyTableauSeed
import Paper7.WordMultiTapeRelativeValidity

/-! One fixed public row template reproduces every real clocked family
machine cell, starting with just the supplied data-file literals. -/
namespace Paper7.WordSimulation.MultiTape.FamilyTableau
open CounterCode.Stmt.Emitter BooleanTree UniformTableau NativeBinary

def program (F : Family k) (params : Fin k→Term d) (n L T : Term d):=
  GeneralTableau.program F.machine n L T (registers F) (cells F params n T)
def memWidth (F : Family k) (params : Fin k→Term d) (n L T : Term d):=
  GeneralTableau.memWidth F.machine n L T (registers F) (cells F params n T)

def width (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ):=
  (memWidth F params n L T).eval v
def gates (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ):=
  RelativeSSA.rawGates (n.eval v) (width F params n L T v) ((program F params n L T).rows v)

theorem input_fits (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ) :
    n.eval v≤width F params n L T v:=by
  have h:=GeneralTableau.ends_at F.machine n L T (registers F) (cells F params n T) v
  change n.eval v≤(GeneralTableau.scratch _ _ 8 n L T).eval v+_
  omega

theorem final_bits (F : Family k) (params : Fin k→Term d) (n L T : Term d) (v : Fin d→ℕ)
    (bound : ∀j,(params j).eval v≤L.eval v) (fits : n.eval v≤L.eval v)
    (bits : Fin (n.eval v)→Bool) :
    let W:=(window L T).eval v
    ∀c : Col (controlSize F.machine) (k+F.recordPrinter.scratch+5) 8 W, ∃i : Fin (width F params n L T v),
      i.val=loc (rowBase (n.eval v) (T.eval v) (controlSize F.machine) (k+F.recordPrinter.scratch+5) 8 W) W c ∧
      (RelativeSSA.rawCircuit (n.eval v) (width F params n L T v) (gates F params n L T v)).run bits i=
        pin (-(T.eval v:ℤ)) (MultiTape.run F.machine
          (F.boot (fun j=>(params j).eval v) (memory (List.ofFn bits))) (T.eval v)) c := by
  have checked:=checked_input F params n L T v bound fits bits
  have all_:=GeneralTableau.final_bits F.machine n L T (registers F) (cells F params n T) v
    (F.start (fun j=>(params j).eval v) [] (n.eval v) (L.eval v)) bits checked
  have seed:=F.start_value (fun j=>(params j).eval v) [] (n.eval v) (L.eval v) bound
    (by simpa only [List.length_nil,Nat.zero_add] using fits) bits
  simp only [List.nil_append] at seed
  rw [seed] at all_
  have raw:=RelativeSSA.raw_value bits (width F params n L T v) (input_fits F params n L T v) ((program F params n L T).rows v)
  dsimp only
  intro c
  obtain ⟨i,position_,value⟩:=all_ c
  exact ⟨i,position_,(congrFun raw i).trans value⟩

#print axioms final_bits
end Paper7.WordSimulation.MultiTape.FamilyTableau
