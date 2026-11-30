import Paper7.OrdinaryMenuProbeDigit
import Paper7.WordClassPhysicalLists

/-! One total ordinary counting function and its polynomial-time
pre- and postprocessors on every input byte string. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountingLanguage
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes
theorem extend {X:Type}{s out:X→Files.Word}(f:Prints s out):
    ∃g:Files.Word→Files.Word,Prints id g ∧ ∀x,g (s x)=out x:=by
  unfold Prints at f ⊢
  obtain ⟨D,o,f,A,e,clk,ok⟩:=f
  let g:=fun x=>Fields.bits (f (Fields.word x))
  exact ⟨g,⟨D,o,f,A,e,clk,fun _=>(Fields.word_bits _).symm⟩,
    fun x=>(congrArg Fields.bits (ok x)).trans (Fields.bits_word _)⟩

structure OneCount(L:Files.Word→Bool) where
  Z:Input→ℕ
  member:SharpP Z
  q:Files.Word→Files.Word
  prepare:Prints id q
  after_:Prints (fun x=>pair x (Fields.natField (Z (Fields.word (q x))))) (fun x=>[L x])

theorem from_exact {X:Type} (src query:X→Files.Word) (answer:X→Bool) (Z:Input→ℕ) (mem:SharpP Z)
    (make:Prints src query)
    (finish:Prints (fun x=>pair (src x) (Fields.natField (Z (Fields.word (query x))))) (fun x=>[answer x])) :
    ∃L:Files.Word→Bool,Nonempty (OneCount L) ∧ ∀x,L (src x)=answer x := by
  obtain ⟨q,pre,hit⟩:=extend make
  obtain ⟨read,post,law⟩:=extend finish
  let s:=fun x:Files.Word=>pair x (Fields.natField (Z (Fields.word (q x))))
  let L:=fun x=>(read (s x))[0]?.getD false
  have h:Flag s L:=at_bit (post.reindex s) (constant s [])
  refine ⟨L,⟨⟨Z,mem,q,pre,h⟩⟩,?_⟩
  intro x
  have eq:s (src x)=pair (src x) (Fields.natField (Z (Fields.word (query x)))):=by
    unfold s
    rw [hit]
  change (read (s (src x)))[0]?.getD false=answer x
  rw [eq,law]
  rfl
end Paper7.OrdinaryMenuPublic.CountingLanguage
#print axioms Paper7.OrdinaryMenuPublic.CountingLanguage.from_exact
