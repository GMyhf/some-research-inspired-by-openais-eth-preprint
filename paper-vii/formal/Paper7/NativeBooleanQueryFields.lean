import Paper7.WordMultiTapeScatteredRows

/-! Gather the seven original symbol tracks and the private bit suffix
from the standard self-delimiting binary pair. All source addresses are
proved within the real input length before the simulation is executed. -/
namespace Paper7.NativeBoolean.BinaryQuery
open WordSimulation.MultiTape CounterCode.Stmt.Emitter ScatteredInput

def publicSize (L : Term d):=(Term.constant 7).times L
def publicBase (L : Term d):=(publicSize L).plus (.constant 1)
def choiceBase (L : Term d):=(publicBase L).plus (publicSize L)
def choiceSize (L : Term d):=(publicSize L).plus (.constant 1)
def totalSize (L : Term d):=(choiceBase L).plus (choiceSize L)

theorem sizes (L : Term d) (v : Fin d→ℕ) :
    (publicSize L).eval v=7*L.eval v ∧ (publicBase L).eval v=7*L.eval v+1 ∧
    (choiceBase L).eval v=14*L.eval v+1 ∧ (choiceSize L).eval v=7*L.eval v+1 ∧
    (totalSize L).eval v=21*L.eval v+2:=by
  simp only [publicSize,publicBase,choiceBase,choiceSize,totalSize,Term.times_value,Term.plus,Term.eval,Bin.eval]
  refine ⟨trivial,trivial,?_,trivial,?_⟩ <;> omega

def fields (package choice : Fin k) (L : Term d) (i : Fin k) (h : Fin 9) : Option (ScatteredInput.Field (Term d)):=
  if i=package then if h.val<7 then some ⟨publicBase L,L,7,h.val⟩ else none
  else if i=choice ∧ h=0 then some ⟨choiceBase L,choiceSize L,1,0⟩ else none

theorem bounded (package choice : Fin k) (L : Term d) (v : Fin d→ℕ) (N : ℕ)
    (length_ : (totalSize L).eval v≤N) :
    ∀i h f,fields package choice L i h=some f→(f.values v).valid N:=by
  obtain ⟨_,pbase,cbase,csize,total⟩:=sizes L v
  rw [total] at length_
  intro i h f hit
  unfold fields at hit
  split at hit
  · split at hit
    next lo=>
      cases hit
      intro j hj
      change (publicBase L).eval v+7*j+h.val<N
      change j<L.eval v at hj
      rw [pbase]
      omega
    next hi=>cases hit
  · split at hit
    · cases hit
      intro j hj
      change (choiceBase L).eval v+1*j+0<N
      change j<(choiceSize L).eval v at hj
      rw [cbase,csize] at *
      omega
    · cases hit

#print axioms bounded
end Paper7.NativeBoolean.BinaryQuery
