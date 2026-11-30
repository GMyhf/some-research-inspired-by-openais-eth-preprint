import Paper7.DNNFOriginalMachineRun

/-! End-to-end statement for the physical machine on the original file.
The bit sequence actually written parses as a decomposable projection of
the source CNF, deterministic under pruning and the source uniqueness
hypothesis. The time is a polynomial in public sizes and 2^w. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
open OrdinarySource OrdinaryFile OrdinaryFile.Writer OrdinaryScan BitRows BitStream WordSimulation DefinitionalCNF
open WordSimulation.MultiTape

theorem source_machine {V W : Type} [DecidableEq V] [DecidableEq W] {m n : ℕ} (e : V≃Fin m) (f : W≃Fin n)
    (w : ℕ) (s : Shape (Fin (m+n))) (F : CNF (Fin (m+n))) (prune : Bool)
    (conn : s.asTree.connected) (cover : s.asTree.primal F) (hw : s.asTree.bounded w)
    (unique : prune=true→∀(x : V→Bool)(y z : W→Bool),Holds F (Sum.elim x y ∘ (joined e f).symm)→
      Holds F (Sum.elim x z ∘ (joined e f).symm)→y=z) :
    let src:=(sourceCodec (address (m+n))).bits (s,F)
    let prog:=code m n w s F prune
    let g:=(leaves s*(w+3)-1)*2^w*5
    let H:=bitsBound g (addressWidth m)
    let X:=growthArgument (addressWidth (m+n)) w (leaves s) (occurrences s).length (height s) F.length (literals F)
    ∃(out : Tape)(D : DAG V g),Flat.Printed prog (input src) out ∧
      (file ((address m).via e)).parse out=some (⟨g,D⟩,[]) ∧ out.length≤H ∧
      prog.length≤price src.length (2+growthPoly X) H ∧ D.Decomp ∧ (prune=true→D.Deterministic) ∧
      ∀x,D.sem x D.root ↔ ∃y : W→Bool,Holds F (Sum.elim x y ∘ (joined e f).symm) := by
  let src:=(sourceCodec (address (m+n))).bits (s,F)
  obtain ⟨out,D,done,fmt,sz,_,dec,det,val⟩:=file_projection e f w prune s F conn cover hw unique
  have read:= (ReadBits.source_put (m+n) s F []).1
  change (ReadBits.source (m+n) src).out=some ((s,F),[]) at read
  change (fileRun m n w prune src).out=some out at done
  simp only [fileRun,ReadBits.Result.bind,read,List.isEmpty_nil,if_true,Option.some.injEq] at done
  have act:=bit_output m n w s F prune
  rw [done] at act
  refine ⟨out,D,act,fmt,sz,?_,dec,det,val⟩
  apply (execution_cost e f w s F prune conn cover hw).trans
  have bound:=growth_source m n w s F prune
  unfold price
  gcongr

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.source_machine
