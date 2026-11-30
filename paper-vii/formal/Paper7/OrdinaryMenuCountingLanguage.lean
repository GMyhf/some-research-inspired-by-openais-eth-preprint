import Paper7.OrdinaryMenuSingleDigit
import Paper7.OrdinaryMenuOneCountFiles

/-! A total language on arbitrary files. On every legitimate address its
bit is the required full coefficient bit. A single call to one unrelativized
count suffices on all strings, with ordinary polynomial-time pre- and postprocessing. -/
noncomputable section
namespace Paper7.OrdinaryMenuPublic.CountingLanguage
open NativeDfsControl NativeDfsControl.Files NativeValueOracle WordClass.Physical
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages
open scoped Classical
attribute [local irreducible] Prints Computes

theorem single (δ:ℕ)(three:3≤δ):∃L:Files.Word→Bool,Nonempty (OneCount L) ∧
    ∀a:LiteralFiles.Layout.Native.Bounded.Ask δ,L a.source=a.answer:=by
  obtain ⟨Z,mem,make,finish,_⟩:=LiteralFiles.Layout.Native.Bounded.Ask.one_count three
  exact from_exact _ _ _ Z mem make finish

theorem stable {L:Files.Word→Bool}(o:OneCount L){X:Type}(src:X→Files.Word)(addr:X→Files.Word)
    (real:Prints src addr):
    Prints src (o.q∘addr) ∧ Prints (fun x=>pair (src x) (Fields.natField (o.Z (Fields.word (o.q (addr x)))))) (fun x=>[L (addr x)]):=by
  refine ⟨real.then_ (o.prepare.reindex addr),?_⟩
  let s:=fun x=>pair (src x) (Fields.natField (o.Z (Fields.word (o.q (addr x)))))
  exact (((copy s).first.then_ real).both (copy s).second).then_ (o.after_.reindex addr)
end Paper7.OrdinaryMenuPublic.CountingLanguage
#print axioms Paper7.OrdinaryMenuPublic.CountingLanguage.single
