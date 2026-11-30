import SharpFixedConcreteRowSemantic
import SharpFixedConcretePortValues
import SharpFixedNativeScalarCard

namespace SharpETH.Fixed.ConcreteNative
noncomputable section
open Paper7 NativeDfsActive NativeDfsActive.History NativeDfsLeaf FinitePrecision
open NativeIncidence Concrete Incidence
open scoped Classical

variable {n : ℕ} {F : Formula (Fin n)}

def liftMask (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (σ : Wire F→Bool) : Fin (physicalSize cs hd hc)→Bool :=
  Fin.addCases (fun i=>σ ((orderedId cs hd hc).symm (right (actualRows cs hd hc) i))) (fun _=>false)

def recoverMask (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (a : Fin (physicalSize cs hd hc)→Bool) (w : Wire F) : Bool :=
  let e := physicalOrder (actualRows cs hd hc) (actual_exactly_two cs hd hc)
  a (Fin.castAdd n (e.symm (orderedId cs hd hc w,false)))

theorem recover_lift (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs)
    (σ : Wire F→Bool) : recoverMask cs hd hc (liftMask cs hd hc σ)=σ := by
  funext w
  unfold recoverMask liftMask
  rw [Fin.addCases_left]
  let e := physicalOrder (actualRows cs hd hc) (actual_exactly_two cs hd hc)
  have hr : right (actualRows cs hd hc) (e.symm (orderedId cs hd hc w,false)) =
      orderedId cs hd hc w := (right_is_exact_pair (actualRows cs hd hc)
        (actual_exactly_two cs hd hc) ..).mpr (Or.inl rfl)
  rw [hr,Equiv.symm_apply_apply]

theorem old_left_word (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (σ : Wire F→Bool) (v : Fin (emittedRows cs).length) :
    localWord (leftEnd (input cs hd hc hn)) (Fin.castAdd n v) (liftMask cs hd hc σ) =
      ((emittedRows cs).get v).map σ := by
  change localWord (physicalLeft cs hd hc) (Fin.castAdd n v) (liftMask cs hd hc σ)=_
  unfold physicalLeft
  rw [neutral_old_word]
  have ha : (fun i=>liftMask cs hd hc σ (Fin.castAdd n i)) =
      (fun i=> (σ∘(orderedId cs hd hc).symm) (right (actualRows cs hd hc) i)) := by
    funext i
    simp [liftMask]
  rw [ha]
  have base := physical_left_from_wires (emittedRows cs) (orderedId cs hd hc) v
    (σ∘(orderedId cs hd hc).symm)
  simpa [actualRows,Function.comp_def] using base

theorem accepted_recover (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (a : Fin (physicalSize cs hd hc)→Bool) :
    accepted (input cs hd hc hn) (emittedKind cs) a →
      liftMask cs hd hc (recoverMask cs hd hc a)=a := by
  rintro ⟨hl,hr⟩
  let q:=input cs hd hc hn
  let xs:=actualRows cs hd hc
  let e:=physicalOrder xs (actual_exactly_two cs hd hc)
  funext t
  refine Fin.addCases (fun i=>?_) (fun j=>?_) t
  · let w := right xs i
    have b := hr (Fin.castAdd n w)
    change localPred (emittedKind cs) (Fin.natAdd _ (Fin.castAdd n w))
      (localWord (physicalRight cs hd hc) (Fin.castAdd n w) a)=true at b
    simp only [localPred,Fin.addCases_right,Fin.addCases_left] at b
    unfold physicalRight at b
    rw [neutral_old_word] at b
    obtain ⟨c,hc'⟩ := (equal_row_iff _).mp b
    have m₁ : a (Fin.castAdd n i) ∈ localWord (right xs) w (fun i=>a (Fin.castAdd n i)) :=
      (callback_mem ..).mpr ⟨i,rfl,rfl⟩
    have m₂ : a (Fin.castAdd n (e.symm (w,false))) ∈
        localWord (right xs) w (fun i=>a (Fin.castAdd n i)) :=
      (callback_mem ..).mpr ⟨e.symm (w,false),
        (right_is_exact_pair xs (actual_exactly_two cs hd hc) ..).mpr (Or.inl rfl), rfl⟩
    unfold liftMask recoverMask
    rw [Fin.addCases_left,Equiv.apply_symm_apply]
    exact (hc' _ m₂).trans (hc' _ m₁).symm
  · have b := hl (Fin.natAdd (emittedRows cs).length j)
    change localPred (emittedKind cs) (Fin.castAdd _ (Fin.natAdd _ j))
      (localWord (physicalLeft cs hd hc) (Fin.natAdd _ j) a)=true at b
    simp only [localPred,Fin.addCases_left,Fin.addCases_right] at b
    unfold physicalLeft at b
    rw [neutral_new_word,neutral_exact_pair] at b
    simpa [liftMask] using b.symm

theorem accepted_lift_iff (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n)
    (σ : Wire F→Bool) :
    accepted (input cs hd hc hn) (emittedKind cs) (liftMask cs hd hc σ) ↔ graphOK F σ := by
  let a:=liftMask cs hd hc σ
  rw [←every_left_iff_graph cs hd hc σ]
  constructor
  · intro h v
    have out := h.1 (Fin.castAdd n v)
    simp only [localPred,Fin.addCases_left] at out
    rw [old_left_word cs hd hc hn σ v] at out
    exact out
  · intro h
    constructor
    · intro i
      refine Fin.addCases (fun v=>?_) (fun j=>?_) i
      · simp only [localPred,Fin.addCases_left,old_left_word cs hd hc hn σ]
        exact h v
      · simp only [localPred,Fin.addCases_left,Fin.addCases_right]
        change fixedZero
          (localWord (physicalLeft cs hd hc) (Fin.natAdd (emittedRows cs).length j) a)=true
        unfold physicalLeft
        rw [neutral_new_word,neutral_exact_pair]
        exact Fin.addCases_right ..
    · intro i
      refine Fin.addCases (fun v=>?_) (fun j=>?_) i
      · simp only [localPred,Fin.addCases_right,Fin.addCases_left]
        change rowEval .equal
          (localWord (physicalRight cs hd hc) (Fin.castAdd n v) a)=true
        unfold physicalRight
        rw [neutral_old_word,equal_row_iff]
        refine ⟨σ ((orderedId cs hd hc).symm v),?_⟩
        intro b hb
        obtain ⟨e,he,hb⟩ := (callback_mem ..).mp hb
        rw [←hb]
        change liftMask cs hd hc σ (Fin.castAdd n e)=_
        simp [liftMask,he]
      · simp only [localPred,Fin.addCases_right]

def concreteMaskEquiv (cs : List F) (hd : cs.Nodup) (hc : ∀ C, C∈cs) (hn : 0<n) :
    {a : Fin (physicalSize cs hd hc)→Bool // accepted (input cs hd hc hn) (emittedKind cs) a} ≃
      {a : Wire F→Bool // graphOK F a} where
  toFun a := ⟨recoverMask cs hd hc a.val,(accepted_lift_iff cs hd hc hn _).mp
    (by rw [accepted_recover cs hd hc hn a.val a.property]; exact a.property)⟩
  invFun a := ⟨liftMask cs hd hc a.val,(accepted_lift_iff cs hd hc hn a.val).mpr a.property⟩
  left_inv a := Subtype.ext (accepted_recover cs hd hc hn a.val a.property)
  right_inv a := Subtype.ext (recover_lift cs hd hc a.val)

#print axioms recover_lift
#print axioms accepted_recover
#print axioms accepted_lift_iff
#print axioms concreteMaskEquiv
end
end SharpETH.Fixed.ConcreteNative

