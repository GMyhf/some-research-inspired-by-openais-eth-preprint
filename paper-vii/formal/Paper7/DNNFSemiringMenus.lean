import Paper7.DNNFSemiringSupport
import Paper7.DNNFCounterexample
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A finite menu of globally sound candidate programs is projected
candidate by candidate, then joined by actual OR gates. The exact
price permits different witness types, semirings, leaf widths, and
gate counts. All costs are summed before invoking the fixed hard graph. -/

noncomputable section
namespace Paper7.DNNF.Positive
open scoped BigOperators
open Local
variable {V:Type} [DecidableEq V]

def union : List (Object V)→Object V
  | [] => constant false
  | C::cs => link false C (union cs)

omit [DecidableEq V] in
theorem union_sem (cs:List (Object V)) (x:V→Bool) : (union cs).sem x ↔ ∃C∈cs,C.sem x := by
  induction cs with
  | nil => simp [union]
  | cons c cs ih => simp [union,ih]

omit [DecidableEq V] in
theorem union_size (cs:List (Object V)) : (union cs).size=1+(cs.map (fun c => c.size+1)).sum := by
  induction cs with
  | nil => rfl
  | cons c cs ih => change c.size+(union cs).size+1=_; simp only [ih,List.map_cons,List.sum_cons]; omega

theorem union_decomp (cs:List (Object V)) (h:∀C∈cs,C.dag.Decomp) : (union cs).dag.Decomp := by
  induction cs with
  | nil => exact const_decomp _
  | cons c cs ih =>
    exact Join.decomp _ _ false (h _ List.mem_cons_self)
      (ih (fun d m => h d (List.mem_cons_of_mem _ m))) (by intro e; cases e)

section Menu
variable {J:Type} [Fintype J] (R W:J→Type) [∀j,CommSemiring (R j)] [∀j,DecidableEq (W j)]
    (s w:J→ℕ) (P:∀j,Program (V⊕W j) (R j) (s j)) (small:∀j i,((P j).node i).leafWidth≤w j)

def projected (j:J) : Object V :=
  ⟨s j*cap (w j)+s j,(table (P j) (small j)).dag.project⟩
def menu : Object V := union (Finset.univ.toList.map (projected R W s w P small))

theorem menu_size : (menu R W s w P small).size=1+∑j,(s j*cap (w j)+s j+1) := by
  rw [menu,union_size,List.map_map,Finset.sum_map_toList]
  rfl

theorem menu_sem (nc:∀j,Noncancelling (R j)) (sep:∀j,(P j).Separate) (x:V→Bool) :
    (menu R W s w P small).sem x ↔ ∃j,∃y:W j→Bool,(P j).val (Sum.elim x y) (P j).root≠0 := by
  have one (j:J) : (projected R W s w P small j).sem x ↔ ∃y:W j→Bool,(P j).val (Sum.elim x y) (P j).root≠0 :=
    ((table (P j) (small j)).dag.project_sem (compiled_decomp (P j) (small j) (sep j)) _ x).trans
      (exists_congr (fun y => correct_sem (P j) (small j) (nc j) (Sum.elim x y) _))
  rw [menu,union_sem]
  simp only [List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,one]

theorem menu_decomp (sep:∀j,(P j).Separate) : (menu R W s w P small).dag.Decomp := by
  apply union_decomp
  intro C h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact (table (P j) (small j)).dag.project_decomp (compiled_decomp (P j) (small j) (sep j))

end Menu

theorem plain_exponential (m:ℕ) (hm:0<m) (D:Object (Fin (Counterexample.n m))) (hd:D.dag.Decomp)
    (rep:∀x,D.sem x↔PinnedCNF.modelCount (Counterexample.formula m hm x)=1) :
    Counterexample.base^m≤3*(D.size:ℝ)+1 := by
  open Counterexample in
    let G := family m hm
  have minN : 2≤Fintype.card (Fin (Counterexample.n m)) := by
    rw [Fintype.card_fin,Counterexample.n]
    have := Nat.mul_pos Counterexample.scale_pos hm; omega
  have exp (S:Finset (Fin (Counterexample.n m))) (bal:Balanced (Fintype.card (Fin (Counterexample.n m))) S) :
      m*(1+64^2)*64≤(G.cross S).card := by
    have h := Counterexample.expands m hm S (by simpa using bal)
    change 4*(Counterexample.scale*m)≤12*(G.cross S).card at h
    unfold Counterexample.scale at h
    omega
  have h := G.cover_lower D.dag hd (fun x => (rep x).trans (Counterexample.formula_count m hm x)) minN 64
    (Counterexample.degree m hm) (by decide) m exp
  change (2^65)^m≤(3*D.size+1)*(2^65-1)^m at h
  rw [Counterexample.base,div_pow,div_le_iff₀ (by positivity : 0<((2:ℝ)^65-1)^m)]
  have hc := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast [Nat.cast_sub (by decide : 1≤(2:ℕ)^65)] at hc
  norm_num; exact hc

theorem family_charge {J:Type} [Fintype J] (R W:J→Type) [∀j,CommSemiring (R j)] [∀j,DecidableEq (W j)]
    (m:ℕ) (hm:0<m) (s w:J→ℕ) (P:∀j,Program (Fin (Counterexample.n m)⊕W j) (R j) (s j))
    (small:∀j i,((P j).node i).leafWidth≤w j) (nc:∀j,Noncancelling (R j)) (sep:∀j,(P j).Separate)
    (cover:∀x,(∃j,∃y:W j→Bool,(P j).val (Sum.elim x y) (P j).root≠0) ↔
      PinnedCNF.modelCount (Counterexample.formula m hm x)=1) :
    Counterexample.base^m≤3*((1+∑j,(s j*cap (w j)+s j+1):ℕ):ℝ)+1 := by
  have h := plain_exponential m hm (menu R W s w P small) (menu_decomp R W s w P small sep)
    (fun x => (menu_sem R W s w P small nc sep x).trans (cover x))
  rwa [menu_size] at h

end Paper7.DNNF.Positive

#print axioms Paper7.DNNF.Positive.family_charge
