import Paper7.OrdinaryMenuPhysicalKarp
import Paper7.OrdinaryMenuMatrixDecision

/-! The designated actual child bit on the bare permission file is a
total parity-counting language. Its Karp map is an ordinary polynomial
multitape transducer and lands in the active range on every binary input. -/
noncomputable section
namespace Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
open NativeDfsControl NativeDfsControl.Files NativeValueOracle
open CircuitLanguages CircuitLanguages.Preparation ReductionLanguages Relativized

theorem designated_complete:∃L:Language, (∃F:Input→ℕ,SharpP F ∧ ∀x,L x ↔ (F x).testBit 0=true) ∧
    (∀(j:Job)(k:ℕ)(a:Chronological.dimension j.d=k+2),L j.x ↔ (reflected j k a).val.testBit 0=true) ∧
    ∀(A:Language)(f:Input→ℕ),SharpP f→(∀x,A x ↔ (f x).testBit 0=true)→
      ∃h:Input→RegularHost,∃D:Decider,∃o:Fin D.k,∃g:Input→Input,∃C e:ℕ,
        PrintsWithin D o g (fun n=>C*(n+1)^e) ∧
        ∀x,let j:=result (h x)
          g x=j.x ∧ 2≤Chronological.dimension j.d ∧ (A x ↔ L (g x)) ∧
          ∀(k:ℕ)(live:Chronological.dimension j.d=k+2)(i:Fin (k+2+1)),
            (reflected j k live).val.testBit i.val=(f x).testBit i.val:=by
  obtain ⟨F,member,bit,hard⟩:=complete
  let L:Language:=fun x=>(F x).testBit 0=true
  refine ⟨L,⟨F,member,fun _=>Iff.rfl⟩,?_,?_⟩
  · intro j k a
    change (F j.x).testBit 0=true ↔ _
    rw [bit j k a,original_bit j k a]
  · intro A f mem characteristic
    obtain ⟨h,_,made,holds⟩:=hard f mem
    obtain ⟨D,o,g,C,e,clock,written⟩:=made
    have names (x:Input):g x=(result (h x)).x:=by
      simpa only [PermissionRaw.source,Fields.word_bits] using written x
    refine ⟨h,D,o,g,C,e,clock,?_⟩
    intro x
    refine ⟨names x,(holds x).1,?_,(holds x).2.2⟩
    change A x ↔ (F (g x)).testBit 0=true
    rw [names x,(holds x).2.1]
    exact characteristic x

#print axioms designated_complete
end Paper7.OrdinaryMenuDiagonal.PermissionRaw.Matrix
