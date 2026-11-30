import Paper7.CircuitBlocksRaceCanonicalPrinter

/-! From a nonempty original list of partitions, actually generate the two
canonical candidates and both algorithms for every listed partition. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open NativeDfsControl NativeDfsControl.Files
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open Scratch.Map (media record records)

structure Listing where
  core:Core
  first:Plan core
  rest:List (Plan core)

def Listing.plans (p:Listing):List (Plan p.core):=p.first::p.rest
def Listing.raws (p:Listing):List Partition:=p.plans.map Plan.partition
def Listing.source (p:Listing):Word:=media Partition.original p.raws
def Listing.variants (p:Listing) (direct:Bool):Word:=
  media (fun x:Partition=>Fields.unary (if direct then 1 else 0)++x.original) p.raws
def Listing.candidates (p:Listing):List (Candidate p.core):=
  [⟨whole p.core,true⟩,⟨atomic p.core,false⟩]++
    p.plans.map (fun q=>⟨q,false⟩)++p.plans.map (fun q=>⟨q,true⟩)

theorem partition_nonempty (x:Partition):x.original≠[]:=by
  intro empty
  have length_:=congrArg List.length empty
  change (Fields.unary x.b++Source.sourceFile x.O x.P x.output).length=0 at length_
  rw [List.length_append,ResidueSegments.unary_length] at length_
  omega

theorem first_file:Computes Listing.source (fun p=>p.first.partition.original):=by
  let request:=fun p:Listing=>(⟨0,p.first.partition.original,
    media Partition.original (p.rest.map Plan.partition),partition_nonempty _⟩:CircuitRace.FirstRecord.Request)
  have h:=CircuitRace.FirstRecord.computes.reindex request
  apply CircuitRace.computes_source_congr (h.congr (fun _=>rfl))
  intro p;rfl

theorem recorded {α:Type} {src out:α→Word} (op:Computes src out):
    Computes src (fun p=>record (out p)):=by
  have print:Prints out (fun p=>record (out p)):=
    (substitute out (fun b=>[true,b])).append (constant out [false])
  exact op.then_ print.computes

theorem tagged {α:Type} {src out:α→Word} (i:ℕ) (op:Computes src out):
    Computes src (fun p=>Fields.unary i++out p):=
  op.then_ ((constant out (Fields.unary i)).append (copy out)).computes

theorem variants_computed (direct:Bool):Computes Listing.source (fun p=>p.variants direct):=by
  have one:Prints Partition.original
      (fun x=>Fields.unary (if direct then 1 else 0)++x.original):=
    (constant Partition.original (Fields.unary (if direct then 1 else 0))).append (copy _)
  exact (CircuitRace.MapFiles.computes_map _ _ one.computes).reindex Listing.raws

theorem canonical_computed (mode:Bool):Computes Listing.source
    (fun p=>(canonical mode p.core).partition.original):=by
  have r:Computes (fun p:Listing=>p.first.partition.original)
      (fun p=>(canonical mode p.core).partition.original):=
    (canonical_printed mode).computes.reindex (fun p:Listing=>p.first.partition)
  exact first_file.then_ r

theorem expanded_file (p:Listing):source p.candidates=
    (record (Fields.unary 1++(whole p.core).partition.original)++
      record (Fields.unary 0++(atomic p.core).partition.original))++p.variants false++p.variants true:=by
  simp [source,Listing.candidates,Listing.variants,Listing.raws,Candidate.entry,CircuitRace.Entry.file,
    media,records,List.flatMap_append,List.append_assoc,Function.comp_def]

theorem expanded:Computes Listing.source (fun p=>source p.candidates):=by
  have first:Computes Listing.source (fun p=>record (Fields.unary 1++(whole p.core).partition.original)):=
    recorded (tagged 1 (canonical_computed false))
  have second:Computes Listing.source (fun p=>record (Fields.unary 0++(atomic p.core).partition.original)):=
    recorded (tagged 0 (canonical_computed true))
  exact (((first.append second).append (variants_computed false)).append (variants_computed true)).congr
    (fun p=>(expanded_file p).symm)

theorem Listing.candidates_nonempty (p:Listing):p.candidates≠[]:=by
  simp [Listing.candidates]

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.expanded
