import CanonicalUnusedCount
import CanonicalListCount
import FixedCountPost

namespace SharpETH.Ordinary
open Paper7.NativeDfsControl.Files
open SharpUpper.Canonical (Rows source encodeList unary serial)
open SharpUpper.Canonical.Physical.CPCursor

def hasEmpty (rows : Rows) : Bool := rows.any (·.isEmpty)

theorem computes_has_empty :
    Computes (fun i : ℕ × Rows => source i.1 i.2) (fun i=>[hasEmpty i.2]) := by
  let raw := fun r : List ℕ => encodeList unary r
  let flag := fun r : List ℕ => [r.isEmpty]
  have row : Computes raw flag := by
    apply ((prints_list_count unary).ifEmpty (constant raw [true]) (constant raw [false])).computes.congr
    intro r
    cases r <;> simp [flag,SharpUpper.Canonical.tally]
  let flags := fun rows : Rows => rows.map (·.isEmpty)
  have stream : Computes body (fun rows=>serial ((flags rows).map (fun b=>[b]))) := by
    apply (SharpUpper.Canonical.Loop.computes_serial_map [] raw flag row).congr
    intro r
    simp only [flags,List.map_map,Function.comp_def,flag]
  have result := (stream.then_ (prints_any_serial.reindex flags).computes).congr (by
    intro rows
    change [(flags rows).any id] = [hasEmpty rows]
    simp [flags,hasEmpty,List.any_map])
  exact SharpUpper.Canonical.prints_declared_and_body.second.computes.then_
    (result.reindex Prod.snd)

theorem power_word_actual :
    Prints (fun i : ℕ × Rows => source i.1 i.2)
      (fun i => SharpETH.Output.countWord (2^i.1)) := by
  let src := fun i : ℕ × Rows => source i.1 i.2
  have nfield : Prints src (fun i=>tally i.1) := SharpUpper.Canonical.prints_declared_count
  have p := shifted_count_printer src (fun i=>i.1) (fun _=>[true]) nfield (constant src [true])
  apply p.congr
  intro i
  simp [SharpETH.Output.value]

theorem computes_trivial_count :
    Computes (fun i : ℕ × Rows => source i.1 i.2)
      (fun i=>SharpETH.Output.countWord (if hasEmpty i.2 then 0 else 2^i.1)) := by
  let src := fun i : ℕ × Rows => source i.1 i.2
  have empty := computes_has_empty.then_
    (substitute (fun i : ℕ × Rows => [hasEmpty i.2]) (fun b=>if b then [] else [true])).computes
  apply (SharpUpper.Canonical.Loop.Computes.selectEmpty empty (constant src [false]).computes power_word_actual.computes).congr
  intro i
  cases h : hasEmpty i.2 <;> simp [SharpETH.Output.countWord]

#print axioms computes_has_empty
#print axioms power_word_actual
#print axioms computes_trivial_count
end SharpETH.Ordinary
