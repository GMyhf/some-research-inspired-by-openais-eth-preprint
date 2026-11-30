import Paper7.DegreeThreePlaneStoredXor
import Paper7.DegreeThreePlaneTrace

/-! Actual ordinary single-slot splits and two-slot XORs realize
all stages of the original numeric graph definition, with equality of
the entire bank and no extra cost oracle or proposed traversal. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L} {G:PhysicalGraph}
theorem mark_inj (R:View W C):Function.Injective C.mark:=by
  intro a b eq;rw [R.mark,R.mark] at eq;exact W.signal.injective (R.e_inj eq)
theorem mark_lt (R:View W C) (l:L):C.mark l<C.m:=(R.mark l) ▸ R.e_lt _

theorem run_deck (R:View W C) (S:Stored C G) (tr:ℕ→L) (k:ℕ):
    ∃H,Executes G (splits C tr k) H ∧ Stored (deckCode C tr k) H:=by
  induction k with
  | zero=>exact ⟨G,.done _,S⟩
  | succ k ih=>
    obtain ⟨H,exec,before⟩:=ih
    let l:=Series.keep k (tr k)
    let i:=before.addr l (mark_lt (deckView R tr k) l)
    exact ⟨_,exec.append (.single H i (.done _)),before.split l i rfl⟩

theorem run_links (R:View W C) (S:Stored C G) (ps:List (Wired.Pair L)):
    ∃H,Executes G (links C ps) H ∧ Stored (compileCode C ps) H:=by
  induction ps generalizing W C G with
  | nil=>exact ⟨G,.done _,S⟩
  | cons p ps ih=>
    let a:=S.addr p.val.1 (mark_lt R _);let b:=S.addr p.val.2 (mark_lt R _)
    have ne:a≠b:=fun eq=>p.property (mark_inj R (congrArg Fin.val eq))
    obtain ⟨H,run_,ok⟩:=ih (xorView R p) (S.xor _ _ a b rfl rfl ne)
    exact ⟨H,.link G a b ne run_,ok⟩

theorem run_path (P:Presentation W) {G:PhysicalGraph} (S:Stored P.code G) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):
    ∃H,Executes G (path P.view a b ne es) H ∧ Stored (P.path a b ne es).code H:=by
  let tr:=fun j=>(Frontier.data es a j).1
  let before:=allView P.view
  obtain ⟨H,first_,one⟩:=run_deck before S.ret tr es.length
  obtain ⟨Z,last_,two⟩:=run_links (deckView before tr es.length) one (Passage.line es.length a b ne)
  exact ⟨Z,first_.append last_,two⟩

theorem run_schedule (P:Presentation W) {G:PhysicalGraph} (S:Stored P.code G) (rank:Wired.Pair L→ℕ) (ps:List (Wired.Pair L)):
    ∃H,Executes G (schedule P rank ps) H ∧ Stored (P.schedule rank ps).code H:=by
  induction ps with
  | nil=>exact ⟨G,.done _,S⟩
  | cons p ps ih=>
    obtain ⟨H,first_,one⟩:=ih
    let s:=Schedule.build W rank ps
    let pair:=Growing.signals s p
    obtain ⟨Z,last_,two⟩:=run_path (P.schedule rank ps) one pair.val.1 pair.val.2 pair.property (Growing.across s (Schedule.crossings rank p ps))
    exact ⟨Z,first_.append last_,two⟩

theorem original_trace {n m:ℕ} (T:ExactTable n m):∃G,Executes (Initial.record n m) (originalOps T) G ∧ Stored (crossed T).code G:=
  run_schedule (base n m) (Stored.base_ n m) Occurrence.target (Occurrence.route T)
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.original_trace
