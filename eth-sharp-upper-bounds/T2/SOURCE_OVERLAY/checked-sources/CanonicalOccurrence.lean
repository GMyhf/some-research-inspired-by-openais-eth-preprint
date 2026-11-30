import CanonicalContextMap
import CanonicalUnused
import CanonicalRowsPrints

namespace SharpUpper.Canonical.Physical.CPCursor
open Paper7.NativeDfsControl.Files

/-- A serial of singleton records has real token sequence true,false,b. -/
def hitScan : Scan :=
  ⟨.tag, fun q b => match q with
    | .tag => (.payload,none)
    | .payload => (.reject,none)
    | .reject => (.tag,if b then some true else none)
    | .done => (.done,none)⟩

theorem hitScan_exact (flags : List Bool) :
    hitScan.result .tag (serial (flags.map fun b=>[b])) =
      tally (flags.filter id).length := by
  induction flags with
  | nil => rfl
  | cons b flags ih =>
    cases b
    · change hitScan.result .tag (serial (flags.map fun b=>[b])) = _
      exact ih
    · change true :: hitScan.result .tag (serial (flags.map fun b=>[b])) = _
      rw [ih]
      rfl

theorem prints_any_serial :
    Prints (fun flags : List Bool => serial (flags.map fun b=>[b])) (fun flags=>[flags.any id]) := by
  let src := fun flags : List Bool => serial (flags.map fun b=>[b])
  have h : Prints src (fun flags=>tally (flags.filter id).length) :=
    (hitScan.prints.reindex src).congr hitScan_exact
  apply (h.ifEmpty (constant src [false]) (constant src [true])).congr
  intro flags
  have e : (flags.filter id).length = 0 ↔ flags.any id = false := by
    rw [List.length_eq_zero_iff, List.filter_eq_nil_iff, List.any_eq_false]
  cases he : flags.any id
  · have z := e.mpr he
    simp [tally,z]
  · have z : (flags.filter id).length ≠ 0 := by intro x; have h := e.mp x; rw [he] at h; contradiction
    simp [tally,z]

def anyRow (v : Nat) (r : List Nat) : Bool := r.any fun c=>c/2==v

theorem computes_row_hit :
    Computes (fun a : Nat × List Nat => pair (tally a.1) (encodeList unary a.2))
      (fun a=>[anyRow a.1 a.2]) := by
  -- The immutable context is the unary candidate ID; its byte length is its value.
  let hit := fun (ctx : Word) (c : Nat) => [decide (c/2=ctx.length)]
  have point : Computes (fun a : Word × Nat => pair a.1 (unary a.2))
      (fun a => hit a.1 a.2) := by
    let src := fun a : Word × Nat => pair a.1 (unary a.2)
    have x := (fst_ (fun a : Word × Nat => a.1) (fun a => unary a.2)).length_
    have y := snd_ (fun a : Word × Nat => a.1) (fun a => unary a.2)
    exact ((y.both x).then_ (prints_same_id.reindex (fun a : Word × Nat => (a.2,a.1.length)))).computes
  let f := fun a : Nat × List Nat => (tally a.1,a.2)
  have stream := (Loop.computes_context_map 0 unary hit point).reindex f
  let g := fun a : Nat × List Nat => a.2.map (fun c=>decide (c/2=a.1))
  have v : Computes (fun a : Nat × List Nat => pair (tally a.1) (encodeList unary a.2))
        (fun a=>serial ((g a).map (fun b=>[b]))) :=
    stream.congr (by intro a; simp [f,hit,g,tally,List.map_map,Function.comp_def])
  exact (v.then_ (prints_any_serial.reindex g).computes).congr
    (by
      intro a
      change [(g a).any id] = [anyRow a.1 a.2]
      simp only [g,anyRow,List.any_map]
      congr 2)

theorem computes_formula_hit :
    Computes (fun a : Nat × Rows => pair (tally a.1) (body a.2))
      (fun a=>[appears a.2 a.1]) := by
  let hit := fun (ctx : Word) (r : List Nat) => [anyRow ctx.length r]
  have point : Computes (fun a : Word × List Nat => pair a.1 (encodeList unary a.2))
      (fun a => hit a.1 a.2) := by
    have x := (fst_ (fun a : Word × List Nat => a.1) (fun a => encodeList unary a.2)).length_
    have y := snd_ (fun a : Word × List Nat => a.1) (fun a => encodeList unary a.2)
    exact (x.both y).computes.then_ (computes_row_hit.reindex (fun a : Word × List Nat => (a.1.length,a.2)))
  let f := fun a : Nat × Rows => (tally a.1,a.2)
  have stream := (Loop.computes_context_map [] (encodeList unary) hit point).reindex f
  let g := fun a : Nat × Rows => a.2.map (anyRow a.1)
  have v : Computes (fun a : Nat × Rows => pair (tally a.1) (body a.2))
        (fun a=>serial ((g a).map (fun b=>[b]))) :=
    stream.congr (by intro a; simp [f,hit,g,tally,List.map_map,Function.comp_def])
  exact (v.then_ (prints_any_serial.reindex g).computes).congr
    (by intro a; change [(g a).any id] = [appears a.2 a.1]; simp only [g,List.any_map]; rfl)

#print axioms computes_row_hit
#print axioms computes_formula_hit
end SharpUpper.Canonical.Physical.CPCursor
