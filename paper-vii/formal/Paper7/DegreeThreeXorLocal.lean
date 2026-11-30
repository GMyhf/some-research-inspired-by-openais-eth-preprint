import Paper7.GlobalParityHamiltonianOrder

/-! The eight-vertex exclusive-or gadget of Plesnik/Bosboom, proved
against an actual spanning permutation. The forbidden local four-cycles
are excluded by the ambient Hamiltonian condition, not by an assumed
gadget traversal certificate. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian
open Equiv Equiv.Perm

theorem no_short {V:Type} [Fintype V] (f:Perm V) (tour:f.IsCycleOn Set.univ)
    (k:ℕ) (positive:0<k) (small:k<Fintype.card V) (x:V): (f^k) x≠x:=by
  classical
  intro eq
  have h:f.IsCycleOn (Finset.univ:Finset V):=by simpa only [Finset.coe_univ] using tour
  have divides:Fintype.card V∣k:=by
    simpa only [Finset.card_univ] using (h.pow_apply_eq (Finset.mem_univ x)).mp eq
  exact small.not_ge (Nat.le_of_dvd positive divides)

namespace Xor
variable {V:Type} [Fintype V]

structure Local (f:Perm V) (p:Fin 8↪V) (a b c d:V):Prop where
  out0:f (p 0)=p 1
  out1:f (p 1)=p 3 ∨ f (p 1)=d
  out2:f (p 2)=p 0 ∨ f (p 2)=p 4
  out3:f (p 3)=p 2
  out4:f (p 4)=p 5
  out5:f (p 5)=p 3 ∨ f (p 5)=p 7
  out6:f (p 6)=p 4 ∨ f (p 6)=c
  out7:f (p 7)=p 6
  in0:f.symm (p 0)=a ∨ f.symm (p 0)=p 2
  in3:f.symm (p 3)=p 1 ∨ f.symm (p 3)=p 5
  in4:f.symm (p 4)=p 2 ∨ f.symm (p 4)=p 6
  in7:f.symm (p 7)=p 5 ∨ f.symm (p 7)=b

def forward (f:Perm V) (p:Fin 8↪V) (a c:V):Prop:=
  f a=p 0 ∧ f (p 0)=p 1 ∧ f (p 1)=p 3 ∧ f (p 3)=p 2 ∧
  f (p 2)=p 4 ∧ f (p 4)=p 5 ∧ f (p 5)=p 7 ∧ f (p 7)=p 6 ∧ f (p 6)=c

def backward (f:Perm V) (p:Fin 8↪V) (b d:V):Prop:=
  f b=p 7 ∧ f (p 7)=p 6 ∧ f (p 6)=p 4 ∧ f (p 4)=p 5 ∧
  f (p 5)=p 3 ∧ f (p 3)=p 2 ∧ f (p 2)=p 0 ∧ f (p 0)=p 1 ∧ f (p 1)=d

theorem routes (f:Perm V) (tour:f.IsCycleOn Set.univ) (large:4<Fintype.card V)
    (p:Fin 8↪V) (a b c d:V) (h:Local f p a b c d):
    forward f p a c ∨ backward f p b d:=by
  have no4 (x:V):f (f (f (f x)))≠x:=by
    simpa only [show (4:ℕ)=1+1+1+1 from rfl,pow_add,pow_one,Perm.mul_apply]
      using no_short f tour 4 (by decide) large x
  have distinct {i j:Fin 8} (ne:i≠j):p i≠p j:=fun eq=>ne (p.injective eq)
  rcases h.out2 with left|right
  · have last:f (p 1)=d:=h.out1.resolve_left (fun eq=>no4 (p 0) (by rw [h.out0,eq,h.out3,left]))
    have upper:f (p 6)=p 4:=by
      rcases h.in4 with eq|eq
      · have e:f (p 2)=p 4:=by rw [←eq,apply_symm_apply]
        exact False.elim (distinct (by decide:(0:Fin 8)≠4) (left.symm.trans e))
      · rw [←eq,apply_symm_apply]
    have middle:f (p 5)=p 3:=h.out5.resolve_right
      (fun eq=>no4 (p 4) (by rw [h.out4,eq,h.out7,upper]))
    have entry:f b=p 7:=by
      rcases h.in7 with eq|eq
      · have e:f (p 5)=p 7:=by rw [←eq,apply_symm_apply]
        exact False.elim (distinct (by decide:(3:Fin 8)≠7) (middle.symm.trans e))
      · rw [←eq,apply_symm_apply]
    exact .inr ⟨entry,h.out7,upper,h.out4,middle,h.out3,left,h.out0,last⟩
  · have upper:f (p 5)=p 7:=h.out5.resolve_left
      (fun eq=>no4 (p 2) (by rw [right,h.out4,eq,h.out3]))
    have last:f (p 6)=c:=h.out6.resolve_left
      (fun eq=>distinct (by decide:(6:Fin 8)≠2) (f.injective (eq.trans right.symm)))
    have lower:f (p 1)=p 3:=by
      rcases h.in3 with eq|eq
      · rw [←eq,apply_symm_apply]
      · have e:f (p 5)=p 3:=by rw [←eq,apply_symm_apply]
        exact False.elim (distinct (by decide:(7:Fin 8)≠3) (upper.symm.trans e))
    have entry:f a=p 0:=by
      rcases h.in0 with eq|eq
      · rw [←eq,apply_symm_apply]
      · have e:f (p 2)=p 0:=by rw [←eq,apply_symm_apply]
        exact False.elim (distinct (by decide:(4:Fin 8)≠0) (right.symm.trans e))
    exact .inl ⟨entry,h.out0,lower,h.out3,right,h.out4,upper,h.out7,last⟩

theorem exclusive (f:Perm V) (tour:f.IsCycleOn Set.univ) (large:4<Fintype.card V)
    (p:Fin 8↪V) (a b c d:V) (outside:∀i,a≠p i ∧ b≠p i) (h:Local f p a b c d):
    (forward f p a c ∧ f b≠p 7) ∨ (backward f p b d ∧ f a≠p 0):=by
  rcases routes f tour large p a b c d h with front|back
  · refine .inl ⟨front,?_⟩
    intro eq
    exact (outside 5).2 (f.injective (eq.trans front.2.2.2.2.2.2.1.symm))
  · refine .inr ⟨back,?_⟩
    intro eq
    exact (outside 2).1 (f.injective (eq.trans back.2.2.2.2.2.2.1.symm))

end Xor
end Paper7.DegreeThreeHamiltonian
#print axioms Paper7.DegreeThreeHamiltonian.Xor.routes
#print axioms Paper7.DegreeThreeHamiltonian.Xor.exclusive
