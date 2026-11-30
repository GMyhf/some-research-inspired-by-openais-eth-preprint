import Paper7.AlgebraOccurrenceCycle

/-! Clause widths, variable occurrences and literal-incidence counts of
the economical physical clone. The upper bound is three times the raw
literal-positions count, with no extra representative per pin. -/

namespace Paper7.OccurrenceCycle

open DefinitionalCNF CNFCloning OrdinaryPermissions Finset
open scoped Classical BigOperators

variable {V I:Type} [Fintype V] [Fintype I]

theorem enumerate_sum {A:Type} (μ:CNF A→ℕ) (z:μ []=0) (ap:∀a b,μ (a++b)=μ a+μ b) (f:I→CNF A) :
    μ (enumerate f)=∑i,μ (f i) := by
  have fl (l:List (CNF A)): μ l.flatten=(l.map μ).sum := by
    induction l with
    | nil=>exact z
    | cons h t ih=>simp only [List.flatten_cons,ap,List.map_cons,List.sum_cons,ih]
  rw [enumerate,fl,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (Fintype.equivFin I).symm (fun i=>μ (f i))

theorem count_list {A:Type} (p:A→Bool) (n:ℕ) (f:Fin n→A) :
    (List.ofFn f).countP p=∑i,if p (f i) then 1 else 0 :=by
  induction n with
  | zero=>simp
  | succ n ih=>simp only [List.ofFn_succ,List.countP_cons,ih,Fin.sum_univ_succ];omega

variable (F:CNF V)

theorem economical_size : lengthSum (cloned F)≤3*lengthSum F := by
  have aa {A:Type} (x y:CNF A):lengthSum (x++y)=lengthSum x+lengthSum y:=by simp [lengthSum]
  rw [cloned,aa,source_positions,implications,enumerate_sum lengthSum rfl aa]
  have hh (c:Copy F):lengthSum (block F c)≤2:=by by_cases h:1<count F c.1 <;> simp [block,h,lengthSum]
  have sum:=sum_le_sum (s:=univ) (fun c _=>hh c)
  simp only [sum_const,card_univ,smul_eq_mul,copy_count] at sum
  omega

theorem source_once (v:Copy F) : occurrences (source F) v=1 := by
  simp only [occurrences,source,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  simp_rw [count_list]
  simp only [decide_eq_true_eq]
  change (∑i,∑j,if name F ⟨i,j⟩=v then 1 else 0)=1
  rw [←Fintype.sum_sigma (fun x:Position F=>if name F x=v then (1:ℕ) else 0)]
  rw [←(name F).symm.sum_comp];simp

theorem degree_three (v:Copy F) : occurrences (cloned F) v≤3 := by
  classical
  rw [cloned,occurrences_append,source_once,implications,enumerate_sum (fun S=>occurrences S v) rfl (fun _ _=>occurrences_append ..)]
  let indicator (a:Copy F):ℕ:=if a=v then 1 else 0
  have small (c:Copy F): occurrences (block F c) v ≤ indicator c+indicator (rotate F c) := by
    by_cases h:1<count F c.1 <;> simp [occurrences,block,h,indicator,List.countP_cons,Nat.add_comm]
  have sum:=sum_le_sum (s:=univ) (fun c _=>small c)
  rw [sum_add_distrib,Equiv.sum_comp (rotate F)] at sum
  have hh:(∑c,indicator c)=1:=by simp [indicator]
  rw [hh] at sum;omega

theorem width (w:ℕ) (hw:2≤w) (base:∀c∈F,c.length≤w) : ∀c∈cloned F,c.length≤w := by
  intro c hc
  rcases List.mem_append.mp hc with hc|hc
  · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hc
    exact (List.length_ofFn ..).le.trans (base _ (List.getElem_mem _))
  · obtain ⟨t,ht,hc⟩:=List.mem_flatten.mp hc
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ht
    let u:Copy F:=(Fintype.equivFin _).symm i
    change c∈block F u at hc
    by_cases h:1<count F u.1
    · simp only [block,if_pos h,List.mem_singleton] at hc;rw [hc];exact hw
    · simp [block,h] at hc

omit [Fintype V] in
theorem occurs_of_literal {v:V} {S:Clause V} (hc:S∈F) {x:Literal V} (hv:x∈S) (he:x.1=v) :
    0<count F v := by
  obtain ⟨i,hi,ei⟩:=List.mem_iff_getElem.mp hc
  obtain ⟨j,hj,ej⟩:=List.mem_iff_getElem.mp hv
  subst S
  apply Fintype.card_pos_iff.mpr
  exact ⟨⟨⟨⟨i,hi⟩,⟨j,hj⟩⟩,(congrArg Prod.fst ej).trans he⟩⟩

#print axioms economical_size
#print axioms source_once
#print axioms degree_three
#print axioms width
#print axioms occurs_of_literal

end Paper7.OccurrenceCycle
