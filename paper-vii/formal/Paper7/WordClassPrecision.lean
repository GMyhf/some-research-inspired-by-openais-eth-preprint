import Paper7.WordClassOpcodes

/-! Precision is an ordinary data vector. A set bit at position j means that
coordinate j is available. The result of one successful division can feed the
precision input of the next instruction. Only one full-width inversion is built. -/
namespace Paper7.WordClass.Dynamic

open WordSimulation WordSimulation.Division

inductive Port (w : ℕ) where
  | valid
  | loss (v : Fin w)
  | available (i : Fin w)
  | value (i : Fin w)

def finish (w : ℕ) : Block ((I⊕ResultPort w)⊕Fin w) (Port w) :=
  (Block.fork (andWords (fun i=>Sum.inl (Sum.inr (.value i))) Sum.inr) (.wire id)).project fun
    | .valid=>.inr (.inl (.inr .valid))
    | .loss i=>.inr (.inl (.inr (.loss i)))
    | .available i=>.inr (.inr i)
    | .value i=>.inl i

def program (num den tags : Fin w→I) : Block I (Port w) :=
  (divide num den).thread ((shiftWord (Sum.inl ∘ tags) (fun i=>.inr (.loss i))).thread (finish w))

theorem gates (num den tags : Fin w→I) :
    (program num den tags).gates≤Native.limit w+w*(1+3*w)+w := by
  have div:=divide_cost num den
  have sh:=shiftWord_cost (Sum.inl ∘ tags) (fun i=>Sum.inr (ResultPort.loss i))
  simp only [program,Block.gates_thread,finish,Block.gates_project,Block.gates,andWords_cost]
  change (divide num den).gates+((shiftWord _ _).gates+(w+0))≤_
  unfold Native.limit
  omega

theorem ports (num den tags : Fin w→I) (a : I→Bool) (v : Fin w)
    (hv : a (den v)=true ∧ clearBelow (a ∘ den) v) (k : ℕ) (capacity : k≤w)
    (mask : ∀i : Fin w,a (tags i)=decide (i.val<k)) :
    (program num den tags).run a .valid=(divide num den).run a .valid ∧
    (∀j,(program num den tags).run a (.loss j)=true ↔ j=v) ∧
    (∀j,(program num den tags).run a (.available j)=decide (j.val<k-v.val)) ∧
    ∀j,(program num den tags).run a (.value j)=((divide num den).run a (.value j) && decide (j.val<k-v.val)) := by
  let net:=(divide num den).run a
  let env:=Sum.elim a net
  have flags (j : Fin w) : env (.inr (.loss j))=true ↔ j=v := (divide_outputs num den a v hv).2.1 j
  have selected (j : Fin w) :
      (shiftWord (Sum.inl ∘ tags) (fun i=>.inr (.loss i))).run env j=decide (j.val<k-v.val) := by
    rw [shiftWord,Block.run_vector,select_one _ _ _ _ flags]
    unfold shiftedBit
    split
    next h =>
      change a (tags ⟨v.val+j.val,h⟩)=_
      rw [mask]
      have same : v.val+j.val<k ↔ j.val<k-v.val := by omega
      exact decide_eq_decide.mpr same
    next h =>
      have hk : ¬j.val<k-v.val := by omega
      simp [Block.run,hk]
  refine ⟨rfl,fun j=>(divide_outputs num den a v hv).2.1 j,selected,?_⟩
  intro j
  simp only [program,Block.run_thread,finish,Block.run_project,Block.run,Sum.elim_inl,andWords_correct]
  change (net (.value j) && (shiftWord (Sum.inl ∘ tags) (fun i=>.inr (.loss i))).run env j)=_
  rw [selected]

def word (num den tags : Fin w→I) (a : I→Bool) :=
  bitWord (fun i=>(program num den tags).run a (.value i))

theorem representative (num den tags : Fin w→I) (a : I→Bool) (v : Fin w)
    (hv : a (den v)=true ∧ clearBelow (a ∘ den) v) (k : ℕ) (capacity : k≤w)
    (mask : ∀i : Fin w,a (tags i)=decide (i.val<k)) :
    (word num den tags a).toNat=(returned num den a).toNat%2^(k-v.val) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases h:j<w
  · let i : Fin w:=⟨j,h⟩
    have V := (ports num den tags a v hv k capacity mask).2.2.2 i
    have a1 := bitWord_digit (fun t=>(program num den tags).run a (.value t)) i
    have a2 := bitWord_digit (fun t=>(divide num den).run a (.value t)) i
    change (word num den tags a).toNat.testBit j=(program num den tags).run a (.value i) at a1
    change (returned num den a).toNat.testBit j=(divide num den).run a (.value i) at a2
    rw [a1,a2,V,Bool.and_comm]
  · have l : (word num den tags a).toNat.testBit j=false :=
      BitVec.getLsbD_of_ge (word num den tags a) j (by omega)
    have b : ¬j<k-v.val := by omega
    simp [l,b]

end Paper7.WordClass.Dynamic
#print axioms Paper7.WordClass.Dynamic.ports
#print axioms Paper7.WordClass.Dynamic.representative
