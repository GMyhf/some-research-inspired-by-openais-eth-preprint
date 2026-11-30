import Paper7.NativeDfsFileArguments
import Paper7.NativeDfsGroupFile
/-! The compound arithmetic request is assembled from physical source
fields and two already returned words. The same fixed ordinary file
machine computes addition or multiplication on the entire jet. -/
noncomputable section
namespace Paper7.NativeDfsLeaf.RingFiles
open NativeDfsControl.Files NativeDfsLagrange.Original NativeDfsLagrange FinitePrecision NativeGraphFrame
open PermissionModulusSchedule PermissionJetRingRegisters PermissionCoordinateInput
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages WordSimulation.MultiTape CounterCode.Stmt.Emitter

abbrev Element (s w ell:ℕ):=AlgebraWord (PermissionModulusLift.lifted s) w ell
def block (s w ell:ℕ) (x:Element s w ell):List Bool:=
  xBlock w ell (degree s) (array _ (PermissionModulusLift.monic s) (real_degree s) x)
def head (s w ell:ℕ):List Bool:=(RawFamily.header (params s w ell 2 0) 5 le_rfl).flatMap (bytes (by decide:5≤252))

theorem two (s w ell:ℕ) (x y:Element s w ell):samples s w ell 2 (NativeDfsGroup.pair x y)=block s w ell x++block s w ell y:=by
  change (block s w ell x++(block s w ell y++[]))=_
  rw [List.append_nil]

theorem framed {α:Type u} (s w ell:α→ℕ) (x y:(i:α)→Element (s i) (w i) (ell i)) {a:α→List Bool}
    (hdr:Prints a (fun i=>head (s i) (w i) (ell i)))
    (left:Prints a (fun i=>block (s i) (w i) (ell i) (x i))) (right:Prints a (fun i=>block (s i) (w i) (ell i) (y i))):
    Prints a (fun i=>Fields.bits (RawFamily.binarySource (by decide:5≤252) (params (s i) (w i) (ell i) 2 0)
      (samples (s i) (w i) (ell i) 2 (NativeDfsGroup.pair (x i) (y i))))) := by
  have p:=(left.append right).then_ (substitute _ (fun b=>bytes (by decide:5≤252) (.payload b)))
  apply (hdr.append (p.append (constant a (bytes (by decide:5≤252) .end_)))).congr;intro i
  simp only [head,RawFamily.binarySource,exact_bytes,RawFamily.file,List.flatMap_append,List.flatMap_singleton,List.flatMap_map,two,List.append_assoc]

theorem computed {α:Type u} (times:Bool) (s w ell:α→ℕ) (x y:(i:α)→Element (s i) (w i) (ell i)) {a:α→List Bool}
    (hdr:Prints a (fun i=>head (s i) (w i) (ell i)))
    (left:Prints a (fun i=>block (s i) (w i) (ell i) (x i))) (right:Prints a (fun i=>block (s i) (w i) (ell i) (y i))):
    Prints a (fun i=>block (s i) (w i) (ell i) (NativeDfsGroup.combine times (x i) (y i))):=by
  obtain ⟨D,o,F,A,e,real,result⟩:=NativeDfsGroup.file times
  exact (framed s w ell x y hdr left right).raw real (fun i=>result (s i) (w i) (ell i) (x i) (y i))

theorem width (s w ell:ℕ) (x:Element s w ell):(block s w ell x).length=ell*degree s*w:=PermissionCoordinateInput.bytes ..
end Paper7.NativeDfsLeaf.RingFiles
#print axioms Paper7.NativeDfsLeaf.RingFiles.computed
