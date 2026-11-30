import Paper7.DegreeThreePlaneNumbered
import Paper7.DegreeThreePlaneBatchFile

/-! The original incidence table defines a complete chronological
list of natural slot operations by reading the true named graph at
every step. These definitions make the interface to the closed-address
source printer independent of any choice of a physical realizing file. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
open PlaneCross PlaneCross.Physical
open scoped Classical
variable {L:Type} {W:Wired L} {C:Code L}
def splits (C:Code L) (track:ℕ→L):(k:ℕ)→List Op
  | 0=>[]
  | k+1=>splits C track k++[.single ((deckCode C track k).mark (Series.keep k (track k)))]
def links (C:Code L):(ps:List (Wired.Pair L))→List Op
  | []=>[]
  | p::ps=>.link (C.mark p.val.1) (C.mark p.val.2)::links (xorCode C p.val.1 p.val.2) ps

def path (R:View W C) (a b:W.E) (ne:a≠b) (es:List (W.E×Bool)):List Op:=
  let tr:=fun j=>(Frontier.data es a j).1
  let c:=allCode R
  splits c tr es.length++links (deckCode c tr es.length) (Passage.line es.length a b ne)
def phase {U:Wired L} {ps:List (Wired.Pair L)} (s:Growing.State U ps) (P:Presentation s.net)
    (p:Wired.Pair L) (xs:List (Fin ps.length)):List Op:=
  path P.view (Growing.signals s p).val.1 (Growing.signals s p).val.2 (Growing.signals s p).property (Growing.across s xs)

def schedule (P:Presentation W) (rank:Wired.Pair L→ℕ):(ps:List (Wired.Pair L))→List Op
  | []=>[]
  | p::ps=>schedule P rank ps++phase (Schedule.build W rank ps) (P.schedule rank ps) p (Schedule.crossings rank p ps)

def originalOps {n m:ℕ} (T:ExactTable n m):List Op:=schedule (base n m) Occurrence.target (Occurrence.route T)

inductive Executes:PhysicalGraph→List Op→PhysicalGraph→Prop
  | done (G):Executes G [] G
  | single (G) (a:Fin G.M) {ops Z}:Executes (Split.out ⟨G,a⟩) ops Z→Executes G (.single a.val::ops) Z
  | link (G) (a b:Fin G.M) (ne:a≠b) {ops Z}:Executes (xorOut G a b ne) ops Z→Executes G (.link a.val b.val::ops) Z
namespace Executes
theorem append {G H Z:PhysicalGraph} {s t:List Op} (a:Executes G s H) (b:Executes H t Z):Executes G (s++t) Z:=by
  induction a with
  | done=>exact b
  | single G i _ ih=>exact .single G i (ih b)
  | link G i j ne _ ih=>exact .link G i j ne (ih b)
theorem valid {G Z:PhysicalGraph} {s:List Op} (h:Executes G s Z):safe G.M s:=by
  induction h with
  | done=>trivial
  | single G i _ ih=>exact ⟨i.isLt,ih⟩
  | link G i j ne _ ih=>exact ⟨⟨i.isLt,j.isLt,fun e=>ne (Fin.ext e)⟩,ih⟩
theorem result {G Z:PhysicalGraph} {s:List Op} (h:Executes G s Z) (ok:safe G.M s):
    (program G s ok).result=Z:=by
  induction h with
  | done=>rfl
  | single G a _ ih=>exact ih ok.2
  | link G a b ne _ ih=>exact ih ok.2
end Executes
end Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.originalOps
#print axioms Paper7.DegreeThreeHamiltonian.PlaneDrawing.Numeric.Trace.Executes.result
