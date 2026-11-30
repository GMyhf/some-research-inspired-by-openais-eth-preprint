import Paper7.NormalBarrierCircuitOrdinary

/-! A whole actual pinned Boolean circuit, occurrence-cloned before
adding private signs. Each group of the genuine reflected zero-mode
source reads its exact low-window bit through a working-ring map. -/

noncomputable section
namespace Paper7.NormalBarrier.CircuitOrdinary
open SharedCircuit TruthComposition DefinitionalCNF NativeNetwork SourceSeats ExposureSeats
open scoped BigOperators Classical
variable {I:Type} [Fintype I] (C:Circuit I)

abbrev baseFormula := TruthCNF.withOutput C.body C.output
abbrev cloned := CNFCloning.encode (baseFormula C)
abbrev slot (i:I) := CNFCloning.root (baseFormula C) (Sum.inl i)

def pinnedModels (z:I→Bool) :
    {y // keep (cloned C) (slot C) z y} ≃ {x // Holds (TruthPins.formula C z) x} where
  toFun y := ⟨fun v=>y.val (CNFCloning.root (baseFormula C) v),by
    rw [TruthPins.formula,holds_append,TruthPins.pin_value]
    exact ⟨((CNFCloning.encode_characterization _ _).mp y.property.1).2,funext y.property.2⟩⟩
  invFun x := ⟨fun c=>x.val c.1,by
    have h:=(holds_append (baseFormula C) (TruthPins.pins C.length z) x.val).mp x.property
    have eq:=(TruthPins.pin_value C.length z x.val).mp h.2
    exact ⟨(CNFCloning.encode_characterization _ _).mpr ⟨rfl,h.1⟩,fun i=>congrFun eq i⟩⟩
  left_inv y := Subtype.ext ((CNFCloning.encode_characterization _ _).mp y.property.1).1.symm
  right_inv _ := rfl

theorem circuit_count {R:Type} [CommRing R] (z:I→Bool) :
    contraction (SourceHost.subdivide (incidence (cloned C) (slot C)) (tensors (R:=R) (cloned C) (slot C) z))=
      if C.eval z then 1 else 0 := by
  rw [contracted,Nat.card_congr (pinnedModels C z),TruthPins.exact_count]
  cases C.eval z <;> simp

abbrev E := Edge (I:=I) (cloned C)
abbrev V := Site (I:=I) (cloned C)
abbrev own := incidence (cloned C) (slot C)

variable {k r b n:ℕ} {R S:Type} [CommRing R] [CommRing S]
  (l:V C→SourceSeats.Word (k+2) r) (c:E C→SourceSeats.Word (k+2) r)
  (slots:E C×Bool ↪ Segment k r b) (good:∀e,Core (cell (seat (slots e) 0)))
  (classes:∀e,cell (seat (slots e) 0)=originalClass (own C) l c e)
  (pol:Units slots→Bool) (g₀:Fin r) (core:∀v,l v 0=g₀)

abbrev circuitChild (z:I→Bool) (g:Fin r) :=
  ExposedSupport.physical (n:=n) (own C) l c slots good classes (tensors (R:=R) (cloned C) (slot C) z) pol g

include core in
theorem circuit_window (ψ:R→+*S) (φ:TruncatedProbeMenu.Base→+*R) (hp:(2:S)^((k+2)+1)=0)
    (z:I→Bool) :
    ψ (contraction (circuitChild (n:=n) C l c slots good classes pol z g₀))=if C.eval z then 1 else 0 := by
  rw [circuitChild,ExposedSupport.return_window _ l c slots good classes _ pol g₀ core ψ φ hp g₀,
    if_pos rfl,circuit_count]
  cases C.eval z <;> simp

end Paper7.NormalBarrier.CircuitOrdinary

#print axioms Paper7.NormalBarrier.CircuitOrdinary.pinnedModels
#print axioms Paper7.NormalBarrier.CircuitOrdinary.circuit_window
