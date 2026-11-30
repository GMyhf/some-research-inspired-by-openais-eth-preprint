import Paper7.UniversalExecution

namespace Paper7.UniversalSemantics

open SharedCircuit UniversalCodec UniversalExecution

variable {s n : ℕ}

def rows : {n : ℕ} → Program (BoolGate (Fin s)) n → ℕ → Fin (width s) → Bool
  | _, .empty, _ => fun _ => false
  | n+1, .push p g, i => if i=n then bits (ofGate g) else rows p i

def assignment (d : ℕ → Fin (width s) → Bool) (x : Fin s → Bool) : UniversalExecution.Input s → Bool :=
  Sum.elim (fun ij => d ij.1.val ij.2) x

theorem encoded (p : Program (BoolGate (Fin s)) n) (hn : n≤s)
    (d : ℕ → Fin (width s) → Bool) (x : Fin s → Bool)
    (hd : ∀ i<n,d i=rows p i) :
    values (build s n hn) (assignment d x)=p.run (BoolGate.interpret x) ∧
      validity (build s n hn) (assignment d x)=true := by
  induction p with
  | empty =>
    refine ⟨?_,rfl⟩
    funext i
    exact i.elim0
  | @push n p g ih =>
    have hns : n≤s := by omega
    have hp := ih hns (by
      intro i hi
      have hh := hd i (by omega)
      simpa only [rows,if_neg (by omega : i≠n)] using hh)
    have hg : d n=bits (ofGate g) := by simpa only [rows,if_pos rfl] using hd n (by omega)
    have hh := advanced (build s n hns) (fun j => Sum.inl (⟨n,by omega⟩,j)) Sum.inr (assignment d x)
    have hv := UniversalRow.encoded hns (ofGate g) x (p.run (BoolGate.interpret x))
    have hd' : assignment d x ∘ (fun j => Sum.inl (⟨n,by omega⟩,j))=bits (ofGate g) := hg
    have hx' : assignment d x ∘ Sum.inr=x := rfl
    rw [hd',hx',hp.1,hp.2,hv.1,hv.2,gate_inverse] at hh
    exact hh

theorem own_description (p : Program (BoolGate (Fin s)) n) (hn : n≤s) (x : Fin s → Bool) :
    values (build s n hn) (assignment (rows p) x)=p.run (BoolGate.interpret x) ∧
      validity (build s n hn) (assignment (rows p) x)=true :=
  encoded p hn (rows p) x (fun _ _ => rfl)

theorem valid_program (n : ℕ) (hn : n≤s) (d : ℕ → Fin (width s) → Bool) (x : Fin s → Bool) :
    validity (build s n hn) (assignment d x)=true ↔
      ∃ p : Program (BoolGate (Fin s)) n, ∀ i<n,d i=rows p i := by
  constructor
  · intro h
    induction n with
    | zero => exact ⟨.empty,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    | succ n ih =>
      have hns : n≤s := by omega
      have hh := (advanced (build s n hns) (fun j => Sum.inl (⟨n,by omega⟩,j)) Sum.inr (assignment d x)).2
      change validity (advance (build s n hns) (fun j => Sum.inl (⟨n,by omega⟩,j)) Sum.inr) (assignment d x)=true at h
      rw [hh,Bool.and_eq_true] at h
      obtain ⟨p,hp⟩ := ih hns h.1
      have hg : ∃ g : Code s n,bits g=d n := (UniversalRow.valid_value _ _ _).mp h.2
      obtain ⟨g,hg⟩ := hg
      refine ⟨.push p (gate g),?_⟩
      intro i hi
      rw [rows]
      by_cases he : i=n
      · subst i
        rw [if_pos rfl]
        have hi : ofGate (gate g)=g := by rcases g with b | (a | ⟨a,b⟩) <;> rfl
        rw [hi]
        exact hg.symm
      · rw [if_neg he]
        exact hp i (by omega)
  · rintro ⟨p,hp⟩
    exact (encoded p hn d x hp).2

#print axioms own_description
#print axioms valid_program

end Paper7.UniversalSemantics
