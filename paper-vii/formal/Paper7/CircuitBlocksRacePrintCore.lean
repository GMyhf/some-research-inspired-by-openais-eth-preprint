import Paper7.CircuitBlocksRaceSize
import Paper7.NativeDfsFileSplit
import Paper7.NativeDfsFileTerms

/-! Extract the actual original gate file from an owner record. Both split
points are physically measured or calculated from the original header. -/
noncomputable section
namespace Paper7.CircuitBlocks.Boundary.Deployment.Race
open SharedCircuit TruthCNF Source NativeDfsControl NativeDfsControl.Files
open CircuitEncoding QuadraticVerifier.RankReduction.Physical.GateQueries
open CircuitLanguages CircuitLanguages.Preparation
open WordSimulation.MultiTape CounterCode.Stmt.Emitter

def originalCore (x:Partition):Core:=⟨x.w,x.g,x.P,x.output⟩
def coreFile (x:Partition):Word:=Code.write (circuit x.P x.output)

def coreLength:Term 5:=
  ((.var 2:Term 5).times ((.constant 6:Term 5).plus ((.constant 2:Term 5).times (.var 4)))).plus
    (((.constant 4:Term 5).times (.var 4)).plus (.constant 1))

theorem core_length (x:Partition):coreLength.eval x.env=x.S:=by
  simp only [coreLength,Term.times_value,Term.plus,Term.eval,Bin.eval]
  change x.g*(6+2*Code.width x.w x.g)+(4*Code.width x.w x.g+1)=x.S
  rw [Partition.S,Code.size]
  change _=x.g*(6+2*Code.width x.w x.g)+4*Code.width x.w x.g+1
  omega

theorem core_size:Prints Partition.original (fun x=>tally x.S):=
  (Files.term Partition.original (by decide:5≤252) Partition.env parameter coreLength).congr
    (fun x=>congrArg tally (core_length x))

theorem stripped:Prints Partition.original (fun x=>Source.sourceFile x.O x.P x.output):=by
  have size_:Prints Partition.original (fun x=>tally (x.b+1)):=(parameter 3).successor
  have contents:=copy Partition.original
  have paired:Prints Partition.original (fun x=>pair (Fields.unary x.b) (Source.sourceFile x.O x.P x.output)):=
    (size_.both contents).then_ (splitAt_ (fun x:Partition=>Fields.unary x.b)
      (fun x=>Source.sourceFile x.O x.P x.output) (fun x=>tally (x.b+1))
      (fun x=>by simp only [Files.tally,List.length_replicate,ResidueSegments.unary_length]))
  exact paired.second

theorem core_printed:Prints Partition.original coreFile:=by
  have file_:Prints Partition.original
      (fun x=>coreFile x++fields (Code.width x.w x.g) (ownerName x.O) (x.w+x.g)):=stripped
  have paired:Prints Partition.original
      (fun x=>pair (coreFile x) (fields (Code.width x.w x.g) (ownerName x.O) (x.w+x.g))):=
    (core_size.both file_).then_ (splitAt_ coreFile
      (fun x=>fields (Code.width x.w x.g) (ownerName x.O) (x.w+x.g)) (fun x=>tally x.S)
      (fun x=>by change (List.replicate x.S true).length=(coreFile x).length;rw [List.length_replicate];rfl))
  exact paired.first

end Paper7.CircuitBlocks.Boundary.Deployment.Race
#print axioms Paper7.CircuitBlocks.Boundary.Deployment.Race.core_printed
