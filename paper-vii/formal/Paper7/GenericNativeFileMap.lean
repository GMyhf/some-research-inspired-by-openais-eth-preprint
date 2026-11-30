import Paper7.WordClassPhysicalLists

/-! An actual uniform multi-tape map of a self-delimiting record file.
Each worker receives only the physically copied public environment and
the selected source record. Addresses, scans, records and output writes
are all charged by the existing clocked machines. -/
noncomputable section
namespace Paper7.GenericNative.FileMap
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open WordClass.Physical NormalBarrier.QuotientRecovery
attribute [local irreducible] Prints Computes

variable {α β : Type}
def source (context : α → Word) (xs : α → List β) (code : β → Word) (a : α) : Word :=
  pair (context a) (FoldFiles.frames ((xs a).map code))
abbrev At (xs : α → List β) := (a : α) × Fin (xs a).length
def request (context : α → Word) (xs : α → List β) (code : β → Word) (p : At xs) :=
  pair (context p.1) (code ((xs p.1)[p.2]))

theorem map_file (context : α → Word) (xs : α → List β) (code : β → Word)
    (result : At xs → Word) (worker : Prints (request context xs code) result) :
    Prints (source context xs code) (fun a => FoldFiles.frames
      ((List.finRange (xs a).length).map (fun j => result ⟨a,j⟩))) := by
  let s:=source context xs code
  let count:=fun a=>(xs a).length
  let indexedSource:=indexed s count
  have records : Prints s (fun a=>FoldFiles.frames ((xs a).map code)) := (copy s).second
  have size : Num s count := (frame_count records).congr (by intro a;simp [count])
  have old : Prints indexedSource (fun p=>s p.1) := (copy indexedSource).first
  have position : Num indexedSource (fun p=>p.2.val) := (copy indexedSource).second
  let ix (p : At xs) : Fin ((xs p.1).map code).length := ⟨p.2.val,by simp⟩
  have actual : Prints indexedSource (fun p=>code ((xs p.1)[p.2])) :=
    (item (old.then_ (records.reindex Sigma.fst)) ix position).congr (by intro p;simp [ix])
  have task : Prints indexedSource (request context xs code) := old.first.both actual
  have output:=task.then_ worker
  have row:=output.both (constant indexedSource [])
  apply (ChoiceGrid.collect s count (fun a j=>pair (result ⟨a,j⟩) []) size row).congr
  intro a
  change (List.finRange (xs a).length).flatMap (fun j=>pair (result ⟨a,j⟩) [])=_
  induction List.finRange (xs a).length with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,List.map_cons,FoldFiles.frames]
    rw [ih]
    simp [Files.pair,CircuitLanguages.Relativized.Counter.Tagged.pairWord,List.append_assoc]

theorem input_length (context : α → Word) (xs : α → List β) (code : β → Word) (a : α) :
    (xs a).length≤(source context xs code a).length := by
  have h:=FoldFiles.length_ ((xs a).map code)
  simp only [List.length_map] at h
  unfold source
  rw [NativeDfsLeaf.Product.pair_size]
  omega

end Paper7.GenericNative.FileMap
#print axioms Paper7.GenericNative.FileMap.map_file
