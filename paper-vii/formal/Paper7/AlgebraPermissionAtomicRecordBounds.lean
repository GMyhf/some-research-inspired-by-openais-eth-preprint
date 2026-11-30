import Paper7.AlgebraPermissionAtomicPrinting

/-! Numeric ranges of the *printed* public fields. Only the actual shift is
encoded, and all output constants are in their actual residue type. -/
namespace Paper7.AtomicRecordBounds
open AtomicProgram AtomicCode AtomicPrinting
variable {I:Type} {w:I→ℕ} {c p:ℕ} {L:List ℕ}
def Bounded (M P:ℕ) (r:Record I):Prop:=
  r.phase≤M ∧ r.width≤P ∧ match r.act with
  | .literal z=>z<2^P
  | .quotient k|.read k=>k≤P
  | _=>True

theorem width (q:Code w c L p):p≤q.peak:=by cases q <;> simp [Code.peak]

theorem records (q:Code w c L p) (M P:ℕ) (ph:L.length≤M) (wp:q.peak≤P) (t:List (Record I))
    (tail:∀r∈t,Bounded M P r):∀r∈emit q t,Bounded M P r:=by
  induction q generalizing t with
  | atom L i hp=>simpa only [emit,List.forall_mem_cons] using And.intro (show Bounded M P ⟨L.length,w i,.input i⟩ from ⟨ph,wp,trivial⟩) tail
  | lit L p hp n=>
    have lo:n%2^p<2^P:=(Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le (Nat.pow_le_pow_right (by decide) wp)
    simpa only [emit,List.forall_mem_cons] using And.intro (show Bounded M P ⟨L.length,p,.literal (n%2^p)⟩ from ⟨ph,wp,lo⟩) tail
  | @bin L p op a b ea eb=>
    change max p (max a.peak b.peak)≤P at wp
    rw [emit]
    apply ea ph (by omega)
    apply eb ph (by omega)
    exact List.forall_mem_cons.mpr ⟨⟨ph,by dsimp;omega,trivial⟩,tail⟩
  | @resize L p q hp a ea=>
    change max q a.peak≤P at wp
    rw [emit]
    apply ea ph (by omega)
    exact List.forall_mem_cons.mpr ⟨⟨ph,by dsimp;omega,trivial⟩,tail⟩
  | @shift L a p k hp hk u ih=>
    change max p u.peak≤P at wp
    have budget:=width u
    rw [emit]
    apply ih (by simp only [List.length_cons] at ph;omega) (by omega)
    exact List.forall_mem_cons.mpr ⟨⟨ph,by dsimp;omega,by change k≤P;omega⟩,tail⟩
  | @read L p q k hp real low a ea=>
    change max q a.peak≤P at wp
    have budget:=width a
    rw [emit]
    apply ea ph (by omega)
    exact List.forall_mem_cons.mpr ⟨⟨ph,by dsimp;omega,by change k≤P;omega⟩,tail⟩

#print axioms records
end Paper7.AtomicRecordBounds
