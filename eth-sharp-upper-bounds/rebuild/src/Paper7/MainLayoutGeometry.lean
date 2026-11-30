import Paper7.MainLayoutRows
import Paper7.MainLayoutSpectrum
import Paper7.MainMeasurements
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.EquivFin

/-! Placing a variable in several auxiliary cells and leaving other cells
empty is a linear pullback. Integer measurement row norms cannot increase
under the pullback to an injectively indexed local block. -/

namespace Paper7.MainLayout
open scoped BigOperators Polynomial
open Polynomial

variable {T A V I F K B S R : Type} [Fintype T] [DecidableEq T] [Fintype V] [DecidableEq V]
variable [Fintype B] [Fintype S] [CommRing R]

def pushRow (cell:B→Option V) (q:B→R) (v:V) : R := ∑ y, if cell y=some v then q y else 0

def fillBlock (cell:B→Option V) (loc:S→V) (x:S→R) (y:B) :=
  ∑ a, if cell y=some (loc a) then x a else 0

omit [Fintype V] in
theorem push_pair (cell:B→Option V) (q:B→R) (loc:S→V) (x:S→R) :
    ∑ a, pushRow cell q (loc a)*x a = ∑ y, q y*fillBlock cell loc x y := by
  classical
  simp only [pushRow,fillBlock,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro a _
  split <;> simp

omit [Fintype V] in
theorem push_cast (cell:B→Option V) (q:B→ℤ) (v:V) :
    ((pushRow cell q v:ℤ):ℚ)=pushRow cell (fun y => (q y:ℚ)) v := by
  unfold pushRow
  rw [Int.cast_sum]
  exact Finset.sum_congr rfl (fun y _ => by split <;> simp)

omit [Fintype V] in
theorem push_norm (cell:B→Option V) (q:B→ℤ) (h : ∀y,|q y|≤1)
    (loc:S→V) (inj:Function.Injective loc) :
    ∑ a, |pushRow cell q (loc a)| ≤ (Fintype.card B:ℤ) := by
  classical
  have one (y:B) : (∑ a, if cell y=some (loc a) then |q y| else 0)≤1 := by
    by_cases he : ∃a,cell y=some (loc a)
    · obtain ⟨i,hi⟩ := he
      simpa [hi,inj.eq_iff] using h y
    · simp [not_exists.mp he]
  calc
    _ ≤ ∑ a, ∑ y, |if cell y=some (loc a) then q y else 0| :=
      Finset.sum_le_sum (fun a _ => Finset.abs_sum_le_sum_abs ..)
    _ = ∑ y, ∑ a, if cell y=some (loc a) then |q y| else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro a _
      split <;> simp
    _ ≤ ∑ _y:B, (1:ℤ) := Finset.sum_le_sum (fun y _ => one y)
    _ = _ := by simp

structure Packing (T A V I F K : Type) (target:I→V) (owner:I→F) where
  cells : K→Label T A→Option V
  place : I→K×Label T A
  source : ∀i, cells (place i).1 (place i).2=some (target i)
  varLabel : V→T→A
  facLabel : F→T→A
  coherent : ∀k u v,cells k u=some v→∀t,(u t).1=varLabel v t
  owns : ∀ i t, ((place i).2 t).2=facLabel (owner i) t

namespace Packing

variable {target:I→V} {owner:I→F}
variable (P:Packing T A V I F K target owner)
variable [LinearOrder A] [Fintype A]

abbrev Location (t:T) (g:A) := {v:V // P.varLabel v t=g}
noncomputable def size (t:T) (g:A) := Fintype.card (P.Location t g)
noncomputable def coordinates (t:T) : (Σ g:A,Fin (P.size t g))≃V :=
  (Equiv.sigmaCongrRight (fun g => (Fintype.equivFin (P.Location t g)).symm)).trans
    (Equiv.sigmaFiberEquiv (fun v => P.varLabel v t))

omit [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq V] in
theorem coordinates_label (t:T) (g:A) (a:Fin (P.size t g)) :
    P.varLabel (P.coordinates t ⟨g,a⟩) t=g :=
  ((Fintype.equivFin (P.Location t g)).symm a).property

noncomputable def physicalRow (p:ℚ[X]) (nodes:T→ℚ) (i:I) (v:V) : ℚ[X] :=
  pushRow (P.cells (P.place i).1) (row p nodes (P.place i).2) v

omit [Fintype V] in
theorem physical_degree (p:ℚ[X]) (nodes:T→ℚ) (i:I) (v:V) :
    (P.physicalRow p nodes i v).natDegree≤p.natDegree := by
  apply natDegree_sum_le_of_forall_le
  intro y _
  split
  · exact row_degree _ _ _ _
  · simp

omit [Fintype V] in
theorem physical_restore (p:ℚ[X]) (nodes:T→ℚ) (i:I) (v:V) :
    (P.physicalRow p nodes i v).eval 0=if v=target i then 1 else 0 := by
  classical
  simp only [physicalRow,pushRow,eval_finset_sum]
  have term (y:Label T A) : (if P.cells (P.place i).1 y=some v then row p nodes (P.place i).2 y else 0).eval 0=
      if y=(P.place i).2 then (if P.cells (P.place i).1 y=some v then (1:ℚ) else 0) else 0 := by
    split_ifs <;> simp_all [row_restores]
  simp only [term,Finset.sum_ite_eq',Finset.mem_univ,if_true,P.source,Option.some.injEq]
  by_cases e:v=target i <;> simp [e,eq_comm]

omit [Fintype V] in
theorem physical_pair (p:ℚ[X]) (nodes:T→ℚ) (i:I) (t:T) (loc:S→V) (x:S→ℚ) :
    ∑ a, (P.physicalRow p nodes i (loc a)).eval (nodes t)*x a =
      ∑ y,(row p nodes (P.place i).2 y).eval (nodes t)*fillBlock (P.cells (P.place i).1) loc x y := by
  rw [← push_pair]
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [physicalRow,pushRow,eval_finset_sum,pushRow]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

end Packing

end Paper7.MainLayout

#print axioms Paper7.MainLayout.push_norm
#print axioms Paper7.MainLayout.Packing.physical_restore
#print axioms Paper7.MainLayout.Packing.physical_pair
