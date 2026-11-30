import CanonicalOccurrence
import TrackGather

/-! Physical per-variable clause-incidence degrees from the same canonical
ragged word as the fixed bridge. No separately supplied incidence profile.
A repeated or opposite-signed literal in a single row counts once here. -/
namespace SharpETH.Compact.CanonicalDegrees
open Paper7.NativeDfsControl.Files (Prints Computes constant fst_ snd_ difference)
open Paper7.ReductionLanguages
open SharpUpper.Canonical
open SharpUpper.Canonical.Physical.CPCursor
open SharpETH.Compact.ActualTrack

def degree (rows : Rows) (v : Nat) := (rows.filter (anyRow v)).length
def one (a : Nat × Rows) : Word := SharpUpper.Canonical.pair (tally a.1) (body a.2)

theorem degree_one : Computes one (fun a => tally (degree a.2 a.1)) := by
  let hit := fun (ctx : Word) (r : List Nat) => [anyRow ctx.length r]
  have point : Computes (fun a : Word × List Nat => SharpUpper.Canonical.pair a.1 (encodeList unary a.2))
      (fun a => hit a.1 a.2) := by
    have x := (fst_ (fun a : Word × List Nat => a.1) (fun a => encodeList unary a.2)).length_
    have y := snd_ (fun a : Word × List Nat => a.1) (fun a => encodeList unary a.2)
    exact (x.both y).computes.then_ (computes_row_hit.reindex (fun a : Word × List Nat => (a.1.length,a.2)))
  let f := fun a : Nat × Rows => (tally a.1,a.2)
  have stream := (Loop.computes_context_map [] (encodeList unary) hit point).reindex f
  let flags := fun a : Nat × Rows => a.2.map (anyRow a.1)
  have packed : Computes one (fun a => serial ((flags a).map (fun b=>[b]))) :=
    stream.congr (by intro a; simp [f,hit,flags,tally,List.map_map,Function.comp_def])
  apply (packed.then_ ((hitScan.prints.reindex (fun a : Nat × Rows =>
    serial ((flags a).map (fun b=>[b])))).congr
      (fun a=> hitScan_exact (flags a))).computes).congr
  intro a
  simp [flags,degree,List.filter_map]

abbrev Job := Nat × Rows
def profile (a : Job) := serial ((List.range a.1).map (fun v=>tally (degree a.2 v)))

theorem gathers : Computes (fun a : Job => source a.1 a.2) profile := by
  let doc := fun a : Job => SharpUpper.Canonical.pair (tally a.1) (body a.2)
  let src := fun a : Job × Nat => SharpUpper.Canonical.pair (doc a.1) (tally a.2)
  have v : Prints src (fun a : Job × Nat=>tally a.2) := snd_ _ _
  have d : Prints src (fun a=>doc a.1) := fst_ _ _
  have rs : Prints src (fun a : Job × Nat=>body a.1.2) := d.second
  have n : Prints src (fun a : Job × Nat=>tally a.1.1) := d.first
  have count := (v.both rs).computes.then_ (degree_one.reindex
    (fun a : Job × Nat => (a.2,a.1.2)))
  have line := count.both (constant src []).computes
  let row := fun a : Job => fun v =>
    if v<a.1 then SharpUpper.Canonical.pair (tally (degree a.2 v)) [] else []
  let diff := (n.both v).then_ (difference (fun a : Job × Nat=>tally a.1.1) (fun a=>tally a.2))
  have hs : Computes src (fun a=>row a.1 a.2) := by
    apply (Loop.Computes.selectEmpty diff.computes (constant src []).computes line).congr
    intro a
    by_cases h : a.2<a.1.1
    · simp [row,h,tally,Paper7.NativeDfsControl.Files.tally,show a.1.1-a.2≠0 by omega]; rfl
    · simp [row,h,tally,Paper7.NativeDfsControl.Files.tally,show a.1.1-a.2=0 by omega]
  have g := gather doc Prod.fst row hs
  have ready : Prints (fun a : Job => source a.1 a.2)
      (fun a => limitInput a.1 (doc a)) := by
    let pre : Prints (fun a : Job=>source a.1 a.2)
        (fun a=>SharpUpper.Canonical.pair (tally a.1) (body a.2)) := SharpUpper.Canonical.prints_declared_and_body
    exact pre.first.both pre
  apply (ready.computes.then_ g).congr
  intro a
  unfold gathered profile serial
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.flatMap_map]
  simp only [row,lt_irrefl,if_false,List.append_nil]
  apply List.flatMap_congr
  intro v hv
  rw [if_pos (List.mem_range.mp hv)]

theorem degree_le (rows : Rows) (v : Nat) : degree rows v ≤ rows.length :=
  List.length_filter_le ..

theorem profile_le (a : Job) : (profile a).length ≤ a.1*(2*a.2.length+1) := by
  unfold profile
  have h : ∀ w ∈ (List.range a.1).map (fun v=>tally (degree a.2 v)),
      w.length ≤ a.2.length := by
    intro w hw
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hw
    simpa only [tally,List.length_replicate] using degree_le a.2 v
  simpa only [List.length_map,List.length_range] using Loop.serial_bound _ _ h

#print axioms degree_le
#print axioms profile_le
#print axioms degree_one
#print axioms gathers
end SharpETH.Compact.CanonicalDegrees






