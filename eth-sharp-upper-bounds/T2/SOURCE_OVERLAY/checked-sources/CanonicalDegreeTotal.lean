import CanonicalDegrees

namespace SharpETH.Compact.CanonicalDegrees
open Paper7.NativeDfsControl.Files (Prints Computes constant substitute)
open Paper7.ReductionLanguages
open SharpUpper.Canonical
open SharpUpper.Canonical.Physical.CPCursor

def total (a : Job) := ((List.range a.1).map (degree a.2)).sum

private theorem serial_true (ds : List Nat) :
    (serial (ds.map tally)).countP id = 2*ds.sum := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (SharpUpper.Canonical.pair (tally d) [] ++ serial (ds.map tally)).countP id = _
    rw [List.countP_append,ih]
    have cnt : (tally d).countP id=d := by
      simp [tally,List.countP_replicate]
    simp only [SharpUpper.Canonical.pair,List.append_nil,show (tally d).length=d from by simp [tally],unary]
    rw [List.countP_append,List.countP_append,cnt]
    simp only [List.countP_singleton,id_eq,Bool.false_eq_true,if_false,List.sum_cons]
    omega

private def keep (b : Bool) : Word := if b then [true] else []
private theorem keep_true (w : Word) : w.flatMap keep = tally (w.countP id) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b <;> simp [ih,keep,tally,List.replicate_succ]

theorem total_executes : Computes (fun a : Job=>source a.1 a.2) (fun a=>tally (total a)) := by
  let raw := fun a : Job => source a.1 a.2
  have doubled : Computes raw (fun a=>tally (2*total a)) := by
    apply (gathers.then_ (substitute profile keep).computes).congr
    intro a
    rw [keep_true]
    congr 1
    simpa only [profile,total,List.map_map,Function.comp_def] using
      serial_true ((List.range a.1).map (degree a.2))
  have ready : Computes raw (fun a=>unary (2*total a)) :=
    doubled.append (constant raw [false]).computes
  apply (ready.then_ (halfScan.prints.reindex (fun a : Job=>unary (2*total a))).computes).congr
  intro a
  change halfScan.result .tag (unary (2*total a))=tally (total a)
  rw [half_sem]
  congr 1
  omega

#print axioms total_executes
end SharpETH.Compact.CanonicalDegrees


