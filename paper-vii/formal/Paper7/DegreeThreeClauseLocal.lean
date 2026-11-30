import Paper7.DegreeThreeXorLocal
import Mathlib.Tactic.FinCases

/-! Bosboom's modified twelve-vertex clause. Exactly one right-side
arc is omitted in any ambient Hamiltonian tour. All additional paths
are ruled out by concrete internal cycles of lengths four, six or eight. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.Clause
open Equiv Equiv.Perm

variable {V:Type}

theorem paired (f:Perm V) (x y u v:V) (xv:x≠v) (uy:u≠y)
    (first:f x=y ∨ f x=u) (second:f v=u ∨ f v=y) (incoming:f.symm y=x ∨ f.symm y=v):
    (f x=y ∧ f v=u) ∨ (f x=u ∧ f v=y):=by
  rcases first with direct|detour
  · refine .inl ⟨direct,second.resolve_right ?_⟩
    intro eq
    exact xv (f.injective (direct.trans eq.symm))
  · refine .inr ⟨detour,?_⟩
    rcases incoming with eq|eq
    · have fy:f x=y:=by rw [←eq,apply_symm_apply]
      exact False.elim (uy (detour.symm.trans fy))
    · rw [←eq,apply_symm_apply]

structure Local (f:Perm V) (p:Fin 12↪V):Prop where
  out0:f (p 0)=p 1 ∨ f (p 0)=p 6
  out1:f (p 1)=p 2
  out2:f (p 2)=p 3 ∨ f (p 2)=p 8
  out3:f (p 3)=p 4
  out4:f (p 4)=p 5 ∨ f (p 4)=p 10
  out6:f (p 6)=p 11
  out7:f (p 7)=p 6 ∨ f (p 7)=p 1
  out8:f (p 8)=p 7
  out9:f (p 9)=p 8 ∨ f (p 9)=p 3
  out10:f (p 10)=p 9
  out11:f (p 11)=p 10 ∨ f (p 11)=p 5
  in1:f.symm (p 1)=p 0 ∨ f.symm (p 1)=p 7
  in3:f.symm (p 3)=p 2 ∨ f.symm (p 3)=p 9
  in5:f.symm (p 5)=p 4 ∨ f.symm (p 5)=p 11

def pattern (f:Perm V) (p:Fin 12↪V) (j:Fin 3):Prop:=
  match j.val with
  | 0=>(f (p 0)=p 6 ∧ f (p 7)=p 1) ∧
      (f (p 2)=p 3 ∧ f (p 9)=p 8) ∧ (f (p 4)=p 5 ∧ f (p 11)=p 10)
  | 1=>(f (p 0)=p 1 ∧ f (p 7)=p 6) ∧
      (f (p 2)=p 8 ∧ f (p 9)=p 3) ∧ (f (p 4)=p 5 ∧ f (p 11)=p 10)
  | _=>(f (p 0)=p 1 ∧ f (p 7)=p 6) ∧
      (f (p 2)=p 3 ∧ f (p 9)=p 8) ∧ (f (p 4)=p 10 ∧ f (p 11)=p 5)

variable [Fintype V]

theorem exactly_one (f:Perm V) (tour:f.IsCycleOn Set.univ) (large:8<Fintype.card V)
    (p:Fin 12↪V) (h:Local f p):∃j:Fin 3,pattern f p j:=by
  have distinct {i j:Fin 12} (ne:i≠j):p i≠p j:=fun eq=>ne (p.injective eq)
  have a:=paired f (p 0) (p 1) (p 6) (p 7) (distinct (by decide)) (distinct (by decide)) h.out0 h.out7 h.in1
  have b:=paired f (p 2) (p 3) (p 8) (p 9) (distinct (by decide)) (distinct (by decide)) h.out2 h.out9 h.in3
  have c:=paired f (p 4) (p 5) (p 10) (p 11) (distinct (by decide)) (distinct (by decide)) h.out4 h.out11 h.in5
  have no4 (x:V):f (f (f (f x)))≠x:=by
    simpa only [show (4:ℕ)=2+2 from rfl,pow_add,pow_two,Perm.mul_apply]
      using no_short f tour 4 (by decide) (by omega) x
  have no6 (x:V):f (f (f (f (f (f x)))))≠x:=by
    simpa only [show (6:ℕ)=2+2+2 from rfl,pow_add,pow_two,Perm.mul_apply]
      using no_short f tour 6 (by decide) (by omega) x
  have no8 (x:V):f (f (f (f (f (f (f (f x)))))))≠x:=by
    simpa only [show (8:ℕ)=2+2+2+2 from rfl,pow_add,pow_two,Perm.mul_apply]
      using no_short f tour 8 (by decide) large x
  rcases a with a|a <;>rcases b with b|b <;>rcases c with c|c
  · exact False.elim (no6 (p 6) (by rw [h.out6,c.2,h.out10,b.2,h.out8,a.2]))
  · exact ⟨2,a,b,c⟩
  · exact ⟨1,a,b,c⟩
  · exact False.elim (no4 (p 4) (by rw [c.1,h.out10,b.2,h.out3]))
  · exact ⟨0,a,b,c⟩
  · exact False.elim (no8 (p 4) (by rw [c.1,h.out10,b.2,h.out8,a.2,h.out1,b.1,h.out3]))
  · exact False.elim (no4 (p 2) (by rw [b.1,h.out8,a.2,h.out1]))
  · exact False.elim (no4 (p 2) (by rw [b.1,h.out8,a.2,h.out1]))

end Paper7.DegreeThreeHamiltonian.Clause
#print axioms Paper7.DegreeThreeHamiltonian.Clause.exactly_one
