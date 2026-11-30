import Paper7.QuadraticVerifierSelectedCertificate

/-! A backward pass on the original gate table. A nonlinear gate is
cut precisely when its output is required to be affine for a later
nonlinear gate. Terminal nonlinear gates remain uncut. -/

namespace Paper7.QuadraticVerifier.SelectedPolicy
open SharedCircuit TruthCNF SelectedDegrees
variable {I : Type} {n : ℕ}

def nonlinearGate (g : Gate I n) : Bool :=
  match g with
  | .input _ | .constant _=>false
  | .binary op _ _=>nonlinear op

def feeds (g : Gate I n) (i : Fin n) : Bool :=
  match g with
  | .input _ | .constant _=>false
  | .binary _ a b=>decide (i=a ∨ i=b)

def propagate (g : Gate I n) (demand : Fin (n+1)→Bool) (i : Fin n) : Bool :=
  demand i.succ || ((demand 0 || nonlinearGate g) && feeds g i)

def choose : {n : ℕ}→Program (Gate I) n→(Fin n→Bool)→Fin n→Bool
  | _,.empty,_=>Fin.elim0
  | _,.push p g,demand=>Fin.cons (nonlinearGate g && demand 0) (choose p (propagate g demand))

theorem gate_clean (g : Gate I n) (demand : Fin (n+1)→Bool) (flags : Fin n→Bool)
    (clean : ∀ i,propagate g demand i=true→flags i=false) :
    localValid g flags=true ∧
      (demand 0=true→(if nonlinearGate g && demand 0 then false else localDirty g flags)=false) := by
  cases g with
  | input i=>simp [localValid,nonlinearGate,localDirty]
  | constant b=>simp [localValid,nonlinearGate,localDirty]
  | binary op i j=>
    have first (need:demand 0=true ∨ nonlinear op=true) : flags i=false := by
      apply clean i
      simp only [propagate,nonlinearGate,feeds]
      rcases need with h|h <;> simp [h]
    have second (need:demand 0=true ∨ nonlinear op=true) : flags j=false := by
      apply clean j
      simp only [propagate,nonlinearGate,feeds,or_true,decide_true,Bool.and_true]
      rcases need with h|h <;> simp [h]
    by_cases hn:nonlinear op=true
    · refine ⟨by simp [localValid,hn,first (Or.inr hn),second (Or.inr hn)],?_⟩
      intro need
      simp [nonlinearGate,hn,need]
    · have off:nonlinear op=false:=Bool.eq_false_iff.mpr hn
      refine ⟨by simp [localValid,off],?_⟩
      intro need
      simp [nonlinearGate,off,localDirty,first (Or.inl need),second (Or.inl need)]

theorem choose_valid (p : Program (Gate I) n) (demand : Fin n→Bool) :
    valid p (choose p demand)=true ∧
      ∀ j,demand j=true→dirty p (choose p demand) j=false := by
  induction p with
  | empty=>exact ⟨rfl,fun j=>Fin.elim0 j⟩
  | @push n p g ih=>
    have old:=ih (propagate g demand)
    have now:=gate_clean g demand (dirty p (choose p (propagate g demand))) old.2
    refine ⟨?_,?_⟩
    · simpa only [valid,choose,Fin.cons_succ,old.1,Bool.true_and] using now.1
    · intro j
      refine Fin.cases ?_ (fun j h=>?_) j
      · simpa only [dirty,choose,Fin.cons_zero,Fin.cons_succ] using now.2
      · apply old.2 j
        simp [propagate,h]

def cut (p : Program (Gate I) n) : Fin n→Bool := choose p (fun _=>false)

theorem cut_valid (p : Program (Gate I) n) : valid p (cut p)=true := (choose_valid p _).1

theorem quadratic {w : ℕ} (p : Program (Gate (Fin w)) n) (o : Fin n) :
    SelectedCount.Quadratic p o (cut p) := certificate p o (cut p) (cut_valid p)

theorem exact {w : ℕ} (p : Program (Gate (Fin w)) n) (o : Fin n) :
    SelectedCount.run p o (cut p)=(Nat.card {x : Fin w→Bool // p.run (Gate.value x) o=true}:ℤ) :=
  SelectedCount.exact p o (cut p) (quadratic p o)

#print axioms choose_valid
#print axioms quadratic
#print axioms exact
end Paper7.QuadraticVerifier.SelectedPolicy
