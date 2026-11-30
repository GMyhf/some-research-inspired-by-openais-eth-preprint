import Paper7.GlobalParityCoordinates
import Mathlib.Data.Finset.Powerset

/-! At a fixed history each derived predicate reads at most one original
acceptance bit. Its entire parity response is consequently an affine
function of that original table. Constants and complemented reads are included. -/
noncomputable section
namespace Paper7.GlobalParitySingleRead
open Finset
open scoped BigOperators Classical
abbrev F:=ZMod 2
variable {I J:Type} [Fintype I] [Fintype J]
def bit (S:Finset I) (i:I):F:=if i∈S then 1 else 0
structure Probe (I:Type) where
  constant:F
  coeff:I→F
def Probe.delta (q:Probe I) (S:Finset I):F:=∑i,q.coeff i*bit S i
def Probe.eval (q:Probe I) (S:Finset I):F:=q.constant+q.delta S
theorem empty (q:Probe I):q.delta ∅=0:=by simp [Probe.delta,bit]
theorem twice (x:F):x+x=0:=by rcases GlobalParityCoordinates.bit x with h|h <;>rw [h] <;>decide
def atom (at_:Option I) (g:Bool→F) (S:Finset I):F:=match at_ with
  | none=>g false | some i=>g (decide (i∈S))
def slope (at_:Option I) (g:Bool→F) (i:I):F:=if at_=some i then g true-g false else 0
def build (slot:J→Option I) (g:J→Bool→F):Probe I:=⟨∑j,g j false,fun i=>∑j,slope (slot j) (g j) i⟩
theorem affine (slot:Option I) (g:Bool→F) (S:Finset I):
    atom slot g S=g false+∑i,slope slot g i*bit S i:=by
  cases slot with
  | none=>simp [atom,slope]
  | some i=>by_cases yes:i∈S
            · simp [atom,slope,bit,yes]
            · simp [atom,slope,bit,yes]
theorem one_read (slot:J→Option I) (g:J→Bool→F) (S:Finset I):
    ∑j,atom (slot j) (g j) S=(build slot g).eval S:=by
  simp only [affine,Finset.sum_add_distrib,build,Probe.eval,Probe.delta,Finset.sum_mul]
  exact congrArg (_+·) (Finset.sum_comm)
def diff (S T:Finset I):Finset I:=(S\T)∪(T\S)
omit [Fintype I] in
theorem diff_size (S T:Finset I):(diff S T).card≤S.card+T.card:=
  card_union_le _ _ |>.trans (Nat.add_le_add (card_le_card sdiff_subset) (card_le_card sdiff_subset))
omit [Fintype I] in
theorem diff_ne (S T:Finset I) (ne:S≠T):(diff S T).Nonempty:=by
  by_contra e;apply ne;ext i
  have none:i∉diff S T:=fun hi=>e ⟨i,hi⟩
  simp only [diff,mem_union,mem_sdiff,not_or] at none;tauto
theorem read_diff (q:Probe I) (S T:Finset I):q.delta (diff S T)=q.delta S+q.delta T:=by
  have parity (i:I):bit (diff S T) i=bit S i+bit T i:=by
    by_cases s:i∈S <;>by_cases t:i∈T <;>simp [bit,diff,s,t,twice]
  simp only [Probe.delta,parity,mul_add,Finset.sum_add_distrib]
#print axioms one_read
end Paper7.GlobalParitySingleRead
end
