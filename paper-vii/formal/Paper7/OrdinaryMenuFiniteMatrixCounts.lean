import Paper7.OrdinaryMenuMatrixDecision
import Paper7.OrdinaryMenuFiniteAnswers

/-! The finite exceptional range of square graph inputs has an ordinary polynomial-clock counting printer. The cutoff is fixed before the printer is chosen. The machine reads the original adjacency bits and returns the canonical binary field of the full Hamiltonian cycle count. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix.Small
open OrdinaryMenuPublic NativeDfsControl NativeDfsControl.Files NativeDfsLeaf NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes

private def table (value:Files.Word→Files.Word):List Files.Word→Files.Word→Files.Word
  | [],_=>[]
  | k::ks,w=>if w=k then value k else table value ks w

private theorem writer (value:Files.Word→Files.Word) (keys:List Files.Word):Prints id (table value keys):=by
  induction keys with
  | nil=>exact constant id []
  | cons k ks old=>
    let test:=((copy (id:Files.Word→Files.Word)).both (constant id k)).then_
      (WordCompare.equal.reindex (fun w:Files.Word=>(w,k)))
    apply (MaskFile.choose test (constant id (value k)) old).congr
    intro w
    by_cases h:w=k <;> simp only [table,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]

private theorem present (value:Files.Word→Files.Word) (w:Files.Word) (keys:List Files.Word) (ok:w∈keys):
    table value keys w=value w:=by
  induction keys with
  | nil=>simp only [List.not_mem_nil] at ok
  | cons k ks old=>
    by_cases h:w=k
    · subst k
      simp only [table,if_true]
    · exact (if_neg h).trans (old ((List.mem_cons.mp ok).resolve_left h))

private theorem bounded (cap:ℕ) (F:Input→ℕ):∃r:Files.Word→Files.Word,Prints id r ∧
    ∀x:Input, x.1 ≤ cap → r (Fields.bits x)=Fields.natField (F x):=by
  let A:Type:=(n:Fin (cap+1))×(Fin n.val→Bool)
  let raw:A→Input:=fun a=>⟨a.1.val,a.2⟩
  let keys:List Files.Word:=(Finset.univ:Finset A).toList.map (Fields.bits∘raw)
  let value:=fun w:Files.Word=>Fields.natField (F (Fields.word w))
  refine ⟨table value keys,writer value keys,?_⟩
  intro x permitted
  let a:A:=⟨⟨x.1,Nat.lt_succ_of_le permitted⟩,x.2⟩
  have here:Fields.bits x∈keys:=List.mem_map.mpr ⟨a,Finset.mem_toList.mpr (Finset.mem_univ a),rfl⟩
  exact (present value _ keys here).trans (congrArg (fun z=>Fields.natField (F z)) (Fields.word_bits x))

theorem counts (bound:ℕ):∃r:Files.Word→Files.Word,Prints id r ∧
    ∀p:Graph, p.n ≤ bound → r (Fields.bits (input p))=Fields.natField (cycles p):=by
  obtain ⟨convert,_,bytes⟩:=CountingLanguage.extend Matrix.ordinary
  obtain ⟨F,_,counts_,_⟩:=Matrix.exact_language
  let answer:=fun x:Input=>F (Fields.word (convert (Fields.bits x)))
  obtain ⟨r,ordinary,agrees⟩:=bounded (bound*bound) answer
  refine ⟨r,ordinary,?_⟩
  intro p small
  have val_:answer (input p)=cycles p:=by
    change F (Fields.word (convert (Fields.bits (input p))))=cycles p
    rw [show convert (Fields.bits (input p))=Fields.bits (signs p) from bytes p,Fields.word_bits]
    exact counts_ p
  exact (agrees (input p) (Nat.mul_le_mul small small)).trans (congrArg Fields.natField val_)

#print axioms counts
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix.Small
