import Paper7.AlgebraPermissionUniversalClause

/-! A signed OR row omits exactly its unique all-unsatisfied edge
assignment, so its soft contribution is a difference of two explicit
list products. Renaming variables thereby preserves the soft value. -/
namespace Paper7.PermissionUniversalClause
open Finset DefinitionalCNF
open scoped Classical BigOperators
variable {V U:Type}

def unsat (C:Clause V) (j:Fin C.length):Bool:= !(C[j].2)

theorem rejects (C:Clause V) (x:Fin C.length→Bool):ok C x=false ↔ x=unsat C:=by
  simp only [ok,List.any_eq_false,List.mem_ofFn,forall_exists_index,forall_apply_eq_imp_iff]
  constructor
  · intro h;funext j;have e:=h j
    cases hs:C[j].2 <;> cases hv:x j <;> simp_all [unsat]
  · rintro rfl;intro j;cases hs:C[j].2 <;> simp [unsat] <;> exact hs

noncomputable def weight (C:Clause V) (z:V→Bool) (Q:Matrix Bool Bool ℤ):ℤ:=
  (C.map (fun l=>Q (z l.1) false+Q (z l.1) true)).prod -
  (C.map (fun l=>Q (z l.1) (!l.2))).prod

theorem as_product (C:Clause V) (f:Literal V→ℤ):(∏j:Fin C.length,f C[j])=(C.map f).prod:=by
  rw [←List.prod_ofFn];exact congrArg List.prod (List.ofFn_getElem_eq_map C f)

theorem closed (C:Clause V) (z:V→Bool) (Q:Matrix Bool Bool ℤ):clause C z Q=weight C z Q:=by
  classical
  let K (j:Fin C.length) (b:Bool):ℤ:=Q (z C[j].1) b
  have yes (x:Fin C.length→Bool):
      (if ok C x then (1:ℤ) else 0)*(∏j,K j (x j))=(∏j,K j (x j))-(if x=unsat C then ∏j,K j (x j) else 0):=by
    by_cases e:x=unsat C
    · rw [if_pos e,(rejects C x).mpr e];simp
    · have ok_:ok C x=true:=by cases h:ok C x;exact (e ((rejects C x).mp h)).elim;rfl
      rw [if_neg e,ok_];simp
  unfold clause
  change (∑x:Fin C.length→Bool,(if ok C x then (1:ℤ) else 0)*(∏j,K j (x j)))=_
  simp_rw [yes];rw [sum_sub_distrib]
  have total:(∑x:Fin C.length→Bool,∏j,K j (x j))=∏j:Fin C.length,∑b:Bool,K j b:=by
    convert (Fintype.prod_sum K).symm using 1
  rw [total];simp only [sum_ite_eq',mem_univ,ite_true,Fintype.sum_bool]
  unfold weight
  congr 1
  · rw [←as_product];apply prod_congr rfl;intro j _;exact add_comm ..
  · rw [←as_product];rfl

theorem relabel (f:V→U) (C:Clause V) (z:U→Bool) (Q:Matrix Bool Bool ℤ):
    clause (C.map (fun l=>(f l.1,l.2))) z Q=clause C (z∘f) Q:=by
  simp [closed,weight,List.map_map,Function.comp_def]

#print axioms closed
#print axioms relabel
end Paper7.PermissionUniversalClause
