import Paper7.OrdinaryMenuRegularHardImage
import Paper7.OrdinaryMenuBareUniversalLanguage
import Paper7.OrdinaryMenuReflectedParityClass

/-! The ordinary count and parity reductions issue actual original-order cubic permission words, before receiving any answers. Their values retain the original single host per order and the printed complete-question bound. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.RegularImage
open DegreeThreeHamiltonian OrdinaryMenuPublic OrdinaryMenuPublic.FixedSigns OrdinaryMenuPublic.LiteralFiles
open OrdinaryMenuPublic.LiteralFiles.OriginalAllSizes OrdinaryMenuDiagonal.PermissionRaw
open NativeDfsControl NativeDfsControl.Files NativeValueOracle GlobalParityHamiltonianHard NormalBarrier.QuotientRecovery
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages PermissionModulusSchedule Relativized
attribute [local irreducible] Prints Computes root PermissionRaw.source

theorem complete_queries:
    ∃T:Files.Word→Bool,DigitClass T ∧ BareAt T ∧
      Prints PermissionRaw.source (fun j=>FoldFiles.frames (AllRoots.questions j)) ∧
      Prints (AllRoots.answered T) (fun j=>Fields.natField (AllRoots.exactCount j)) ∧
      Prints (AllRoots.answered T∘AllRoots.ownFile) (fun g=>Fields.natField (Nat.card (Supported g.adjacency))) ∧
      ∀f:Input→ℕ,SharpP f→∃p:Input→Compiler.Input,∃h:Input→Host,
        (∀x,(h x).val=job (p x) ∧ Regular.Matrix.admissible (Regular.Matrix.host (p x)) ∧
          restricted (h x).val ∧ (root (h x)).models=f x) ∧
        Prints Fields.bits (fun x=>(Regular.Matrix.host (p x)).raw) ∧ Prints Fields.bits (fun x=>PermissionRaw.source (job (p x))) ∧
        Prints Fields.bits (fun x=>FoldFiles.frames (batch (h x))) ∧
        (∀x,(batch (h x)).length≤(2*2^(root (h x)).l.a)*((root (h x)).l.M*(2*2^(root (h x)).l.a-1)+1)*
          degree (root (h x)).l.variables_*maximum (h x)) ∧
        Prints (fun x=>pair (Fields.bits x) ((batch (h x)).map T)) (fun x=>Fields.natField (f x)):=by
  obtain ⟨T,all_,valid,asked,raw,own,_⟩:=universal_language
  refine ⟨T,all_,valid,asked,raw,own,?_⟩
  intro f haf
  obtain ⟨p,h,graphBytes,signs,law⟩:=all_inputs haf
  have physical:Prints Fields.bits (fun x=>file (h x)):=signs.congr (fun x=>congrArg PermissionRaw.source (law x).1.symm)
  refine ⟨p,h,fun x=>⟨(law x).1,(law x).2.1,(law x).2.2.1,(law x).2.2.2.1⟩,graphBytes,signs,
    physical.then_ (listed.reindex h),fun x=>original_bound (h x),?_⟩
  let s:=fun x=>pair (Fields.bits x) ((batch (h x)).map T)
  let physical_:=fun x:Input=>(⟨h x,(law x).2.2.1⟩:RestrictedHost)
  have read_:=((copy s).first.then_ physical).both (copy s).second
  exact (read_.then_ ((restricted_file (fun q _=>read_on_physical valid q)).reindex physical_)).congr
    (fun x=>congrArg Fields.natField (law x).2.2.2.1)

theorem original_bit_karp:
    ∃L:Language,(∃F:Input→ℕ,SharpP F ∧ ∀x,L x↔(F x).testBit 0=true) ∧
      (∀(j:PermissionRaw.Job)(k:ℕ)(active:Chronological.dimension j.d=k+2),L j.x↔(PermissionRaw.reflected j k active).val.testBit 0=true) ∧
      ∀(A:Language)(f:Input→ℕ),SharpP f→(∀x,A x↔(f x).testBit 0=true)→
        ∃p:Input→Compiler.Input,∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃C e:ℕ,
          PrintsWithin D o g (fun n=>C*(n+1)^e) ∧ Prints Fields.bits (fun x=>(Regular.Matrix.host (p x)).raw) ∧
          ∀x,Regular.Matrix.admissible (Regular.Matrix.host (p x)) ∧ g x=(job (p x)).x ∧
            2≤Chronological.dimension (job (p x)).d ∧ (A x↔L (g x)) ∧
            ∀(k:ℕ)(active:Chronological.dimension (job (p x)).d=k+2)(i:Fin (k+2+1)),
              (PermissionRaw.reflected (job (p x)) k active).val.testBit i.val=(f x).testBit i.val:=by
  obtain ⟨L,member,reads,_⟩:=Matrix.designated_complete
  refine ⟨L,member,reads,?_⟩
  intro A f sharp iff_
  obtain ⟨p,_,graphs,signs,law⟩:=all_inputs sharp
  unfold Prints at signs
  obtain ⟨D,o,g,C,e,clock,printed⟩:=signs
  have words (x:Input):g x=(job (p x)).x:=by simpa only [PermissionRaw.source,Fields.word_bits] using printed x
  refine ⟨p,D,o,g,C,e,clock,graphs,?_⟩
  intro x
  have yes:=(law x).2.2.2.2
  let dim:=Chronological.dimension (job (p x)).d
  let k:=dim-2
  have room:2≤dim:=yes.1
  have active:dim=k+2:=by dsimp [k];omega
  have value:=yes.2.2 k active (0:Fin (k+2+1))
  refine ⟨(law x).2.1,words x,yes.1,?_,yes.2.2⟩
  rw [words x,reads (job (p x)) k active,iff_ x]
  exact (congrArg (·=true) value).symm.to_iff
#print axioms complete_queries
#print axioms original_bit_karp
end Paper7.OrdinaryMenuDiagonal.RegularImage
