import Paper7.GlobalParityZeroPath
import Mathlib.Algebra.BigOperators.Fin

/-! For ambiguity two the exact worst price is n+1. The same fixed calls
decide nonemptiness for ambiguity three, and one unweighted call suffices
for ambiguity one. -/
noncomputable section
namespace Paper7.GlobalParitySmallSupport
open GlobalParitySingleRead GlobalParityZeroPath Finset
open scoped BigOperators Classical
variable {I:Type} [Fintype I]
def total:Probe I:=⟨0,fun _=>1⟩
def column (e:I→Fin n→F) (j:Fin n):Probe I:=⟨0,fun i=>e i j⟩
theorem weights (c:I→F) (S:Finset I):(Probe.mk 0 c).eval S=∑i∈S,c i:=by
  simp only [Probe.eval,Probe.delta,zero_add,bit,mul_ite,mul_one,mul_zero,←Finset.sum_filter]
  simp
theorem total_value (S:Finset I):(total (I:=I)).eval S=(S.card:F):=by rw [total,weights];simp
theorem columns (e:I→Fin n→F) (j:Fin n) (S:Finset I):(column e j).eval S=∑i∈S,e i j:=weights .. 
def observation (e:I→Fin n→F) (S:Finset I):Fin (n+1)→F:=Fin.cases (total.eval S) (fun j=>(column e j).eval S)
def decode (a:Fin (n+1)→F):ℕ:=if a 0≠0 then 1 else if ∃j:Fin n,a j.succ≠0 then 2 else 0
theorem one (S:Finset I) (h:S.card≤1):(total (I:=I)).eval S=1 ↔ S.Nonempty:=by
  rw [total_value,←Finset.card_pos];interval_cases k:S.card <;>simp
theorem nonzero_pair (e:I→Fin n→F) (inject:Function.Injective e) (S:Finset I) (h:S.card=2):
    ∃j:Fin n,(column e j).eval S≠0:=by
  obtain ⟨a,b,ab,rfl⟩:=Finset.card_eq_two.mp h
  by_contra! z
  apply ab;apply inject;funext j
  have c:=z j;rw [columns,Finset.sum_pair ab] at c
  calc e a j=e a j+(e b j+e b j):=by rw [twice,add_zero]
       _=(e a j+e b j)+e b j:=(add_assoc ..).symm
       _=e b j:=by rw [c,zero_add]
theorem exact_two (e:I→Fin n→F) (inject:Function.Injective e) (S:Finset I) (h:S.card≤2):
    decode (observation e S)=S.card:=by
  simp only [decode,observation,Fin.cases_zero,Fin.cases_succ,total_value]
  interval_cases num:S.card
  · have emp:S=∅:=Finset.card_eq_zero.mp num;subst S;simp [columns]
  · simp
  · have y:=nonzero_pair e inject S num;simp [show (2:F)=0 by decide,y]
theorem decision_three (e:I→Fin n→F) (inject:Function.Injective e) (S:Finset I) (h:S.card≤3):
    decode (observation e S)≠0 ↔ S.Nonempty:=by
  by_cases two:S.card≤2
  · rw [exact_two e inject S two,←Finset.card_pos];omega
  · have three:S.card=3:=by omega
    simp only [decode,observation,Fin.cases_zero,Fin.cases_succ,total_value,three,←Finset.card_pos];norm_num [show (3:F)≠0 by decide]
theorem price_two {n:ℕ} (T:GlobalParityZeroPath.Tree (Fin (2^n))) (correct:Correct T 2):n+1≤T.path.length:=by
  have z:=lower T 2 correct
  have size:mass (2^n) (2/2)=1+2^n:=by change (∑i:Fin 2,(2^n).choose i.val)=_;simp [Fin.sum_univ_two]
  rw [Fintype.card_fin,size] at z
  have strict:2^n<2^T.path.length:=by omega
  exact Nat.succ_le_of_lt ((Nat.pow_lt_pow_iff_right (by decide:1<2)).mp strict)
#print axioms exact_two
#print axioms decision_three
#print axioms price_two
end Paper7.GlobalParitySmallSupport
end
