import Paper7.CircuitBlocksContraction

/-! Every signal has a physical root edge and finitely many physical
copy edges. Each copy edge is equated to an earlier parent edge. This
covers arbitrary rooted branching, serial subdivision and fan-out. -/

namespace Paper7.CircuitBlocks
open scoped BigOperators

structure Copies (S : Type) where
  extra : S→ℕ
  parent : (s:S)→(i : Fin (extra s))→Fin (i.val+1)

namespace Copies
variable {S B R : Type} (C : Copies S)

abbrev Wire := (s:S) × Fin (C.extra s+1)

def previous (s : S) (i : Fin (C.extra s)) : Fin (C.extra s+1) :=
  ⟨(C.parent s i).val,by have := (C.parent s i).isLt; omega⟩

def Equal (v : C.Wire→Bool) : Prop := ∀s,∀i : Fin (C.extra s),v ⟨s,i.succ⟩=v ⟨s,C.previous s i⟩

def root (v : C.Wire→Bool) (s : S) := v ⟨s,0⟩

def copy (a : S→Bool) (u : C.Wire) := a u.1

theorem fixed (v : C.Wire→Bool) : C.Equal v ↔ v=C.copy (C.root v) := by
  constructor
  · intro h
    funext u
    obtain ⟨s,⟨j,hj⟩⟩ := u
    change v ⟨s,⟨j,hj⟩⟩=v ⟨s,0⟩
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero => rfl
      | succ j =>
        let i : Fin (C.extra s) := ⟨j,by omega⟩
        have step := h s i
        exact step.trans (ih (C.previous s i).val (C.parent s i).isLt (C.previous s i).isLt)
  · intro e s i
    exact (congrFun e ⟨s,i.succ⟩).trans (congrFun e ⟨s,C.previous s i⟩).symm

def boundaryEquiv : {v : C.Wire→Bool // C.Equal v} ≃ (S→Bool) where
  toFun v := C.root v.val
  invFun a := ⟨C.copy a,fun _ _ => rfl⟩
  left_inv v := Subtype.ext ((C.fixed v.val).mp v.property).symm
  right_inv _ := rfl

def read (atWire : (b:B)→(s:S)→Fin (C.extra s+1)) (b : B) (v : C.Wire→Bool) (s : S) :=
  v ⟨s,atWire b s⟩

def equalityBits [Fintype S] (v : C.Wire→Bool) : Bool :=
  decide (∀s,∀i : Fin (C.extra s),v ⟨s,i.succ⟩=v ⟨s,C.previous s i⟩)

theorem bits_exact [Fintype S] (v : C.Wire→Bool) : C.equalityBits v=true ↔ C.Equal v := by
  simp [equalityBits,Equal]

theorem physical_sum [Fintype S] [DecidableEq S] [Fintype B] [CommSemiring R]
    (atWire : (b:B)→(s:S)→Fin (C.extra s+1)) (f : B→(S→Bool)→R) :
    (∑v:C.Wire→Bool,if C.equalityBits v then ∏b,f b (C.read atWire b v) else 0)=∑a:S→Bool,∏b,f b a := by
  classical
  let g (v : C.Wire→Bool) : R := if C.equalityBits v then ∏b,f b (C.read atWire b v) else 0
  change (∑v,g v)=_
  rw [←Fintype.sum_subtype_add_sum_subtype (C.Equal) g]
  have bad : (∑v:{u : C.Wire→Bool // ¬C.Equal u},g v.val)=0 := Finset.sum_eq_zero (fun v _ => by
    have h := mt (C.bits_exact v.val).mp v.property
    simp [g,h])
  rw [bad,add_zero,←Equiv.sum_comp C.boundaryEquiv (fun a => ∏b,f b a)]
  apply Finset.sum_congr rfl
  intro v _
  have h := (C.bits_exact v.val).mpr v.property
  simp only [g,h,if_true]
  apply Finset.prod_congr rfl
  intro b _
  congr 1
  funext s
  exact congrFun ((C.fixed v.val).mp v.property) ⟨s,atWire b s⟩

theorem physical_size [Fintype S] : Fintype.card C.Wire=∑s,(C.extra s+1) := by
  simp [Wire,Fintype.card_sigma]

end Copies
end Paper7.CircuitBlocks
#print axioms Paper7.CircuitBlocks.Copies.physical_sum
