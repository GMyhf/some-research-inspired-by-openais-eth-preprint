import Paper7.NativeDfsExtensionRows
import Paper7.NativeDfsHermiteFrame

/-! The final origin fold takes all coordinates in the once-selected basis.
Its parameter preparation reuses precisely the original schedule fields
and reads the new coordinate count from the saved original modulus. -/
noncomputable section
namespace Paper7.NativeDfsExtension
open NativeDfsControl NativeDfsControl.Files NativeDfsActive NativeDfsSchedule NativeDfsOrigin.Table
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
attribute [local irreducible] Prints

structure Live where
  field : BinaryProfile
  node : Recovery.Live

def Live.file (r : Live) := Files.pair r.field.bytes r.node.source
private def withCount (q : NativeDfsOrigin.Table.Parent) (e : ℕ) : NativeDfsOrigin.Table.Parent := {q with C:=e}
def Live.parent (r : Live) : NativeDfsOrigin.Table.Parent := withCount r.node.H r.field.e

private theorem withCount_get (q : NativeDfsOrigin.Table.Parent) (e:ℕ) (j:Fin 7):
    (withCount q e).params j=if j=6 then e else q.params j := by
  fin_cases j <;> rfl

private theorem updated_fields {α : Type} (src : α→Files.Word) (q : α→NativeDfsOrigin.Table.Parent)
    (e : α→ℕ) (old : ∀j,Prints src (fun p=>tally ((q p).params j)))
    (count : Prints src (fun p=>tally (e p))) (j : Fin 7):
    Prints src (fun p=>tally ((withCount (q p) (e p)).params j)) := by
  by_cases h:j=6
  · apply count.congr;intro p;rw [withCount_get,if_pos h]
  · apply (old j).congr;intro p;rw [withCount_get,if_neg h]

theorem Live.old_field (j : Fin 7) : Prints Live.file (fun r=>tally (r.node.H.params j)) :=
  (copy Live.file).second.then_ ((NativeDfsActive.Recovery.headers j).reindex Live.node)

theorem Live.coord_count : Prints Live.file (fun r=>tally r.field.e) :=
  (copy Live.file).first.length_.congr (fun r=>congrArg tally (List.length_ofFn (f:=r.field.bits)))

attribute [local irreducible] NativeDfsActive.Recovery.Live.H NativeDfsOrigin.Table.Parent.params withCount
theorem Live.headers (j : Fin 7) : Prints Live.file (fun p=>tally (p.parent.params j)) :=
  updated_fields Live.file (fun p=>p.node.H) (fun p=>p.field.e) Live.old_field Live.coord_count j

private theorem parent_file {α : Type} (s : α→Files.Word) (v : α→NativeDfsOrigin.Table.Parent)
    (fields : ∀j,Prints s (fun i=>tally ((v i).params j))) :
    Prints s (fun i=>(v i).source) := by
  unfold NativeDfsOrigin.Table.Parent.source
  exact Files.frame s (by decide:7≤252) _ (fun _=>[]) fields (constant _ [])

theorem Live.prepared : Prints Live.file (fun p=>p.parent.source) := parent_file Live.file Live.parent Live.headers

structure Recovery where
  live : Live
  rows : List (Entry live.parent)

def Recovery.file (r : Recovery) := Files.pair r.live.file (recordFile r.rows)
def Recovery.problem (r : Recovery) : Problem := ⟨r.live.parent,r.rows⟩

theorem Recovery.ordinary : Computes Recovery.file (fun r=>r.problem.output) := by
  have head:=Live.prepared
  have req : Prints Recovery.file (Problem.source ∘ Recovery.problem) :=
    ((copy Recovery.file).first.then_ (head.reindex Recovery.live)).both (copy Recovery.file).second
  exact req.computes.then_ (Computes.reindex Problem.ordinary Recovery.problem)

end Paper7.NativeDfsExtension
