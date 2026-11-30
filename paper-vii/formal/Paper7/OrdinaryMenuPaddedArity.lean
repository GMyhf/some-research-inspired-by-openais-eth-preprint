import Paper7.OrdinaryMenuPaddedFormula
import Paper7.GlobalParityPermissionAddress
import Paper7.AlgebraPermissionFileBounds

/-! Literal degree and clause width of the same signed padded permission
formula. Every additional variable has exactly its one fixed unit, with
either polarity. No property of a chosen assignment is used. -/
noncomputable section
namespace Paper7.OrdinaryMenuCore.Padded
open DefinitionalCNF CNFCloning OrdinaryPermissions HCPermissions FixedClause OrdinaryMenuThreshold
open PhysicalCells
open scoped Classical BigOperators

theorem renamed_count {X Y:Type} [DecidableEq Y] (F:CNF X) (f:X→Y) (v:Y):
    occurrences (rename f F) v=F.flatten.countP (fun l=>decide (f l.1=v)):=by
  unfold occurrences rename
  rw [←List.map_flatten,List.countP_map]
  rfl

theorem fresh_count {X:Type} [DecidableEq X] {k:ℕ} (sign:Fin k→Bool) (v:X⊕Fin k):
    occurrences (rename Sum.inr (unitRows sign)) v=
      ∑j:Fin k,if Sum.inr j=v then 1 else 0:=by
  simp only [occurrences,rename,unitRows,List.map_ofFn,Function.comp_apply,
    List.map_cons,List.map_nil,List.countP_flatten,List.sum_ofFn,
    List.countP_cons,List.countP_nil,Nat.zero_add,decide_eq_true_eq]

theorem degree {X:Type} [DecidableEq X] {k:ℕ} (F:CNF X) (sign:Fin k→Bool)
    (small:∀x,occurrences F x≤3) (v:X⊕Fin k):occurrences (host F sign) v≤3:=by
  rw [host,joined,occurrences_append,renamed_count,fresh_count]
  rcases v with x|j
  · simpa only [Sum.inl.injEq,Sum.inr_ne_inl,if_false,Finset.sum_const_zero,Nat.add_zero]
      using small x
  · have zero:F.flatten.countP (fun l=>decide (Sum.inl l.1=(Sum.inr j:X⊕Fin k)))=0:=
      List.countP_eq_zero.mpr (fun l _=>by simp)
    rw [zero,Nat.zero_add]
    simp only [Sum.inr.injEq,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    decide

theorem width {X:Type} {k:ℕ} (F:CNF X) (sign:Fin k→Bool)
    (small:∀c∈F,c.length≤3):∀c∈host F sign,c.length≤3:=by
  intro c member
  rcases List.mem_append.mp member with old|fresh
  · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp old
    simpa only [List.length_map] using small q hq
  · obtain ⟨q,hq,rfl⟩:=List.mem_map.mp fresh
    obtain ⟨j,rfl⟩:=List.mem_ofFn.mp hq
    exact (by decide:1≤3)

variable {N K:ℕ} (root:Fin N) (seed:HCPermissions.P (K:=K) (HCSwitch.loopless N)→Bool)

theorem core_degree (v:PermissionFileBounds.Name root K):occurrences (F root seed) v≤3:=
  FixedClause.signed_degree ..

theorem core_width:∀c∈F root seed,c.length≤3:=
  FixedClause.signed_width _ _ 3 (by decide)
    (GlobalParityPermissionAddress.raw_width (HCSwitch.loopless N) root K)

theorem physical_arity {k:ℕ} (sign:Fin k→Bool):
    (∀c∈host (F root seed) sign,c.length≤3) ∧
      ∀v,occurrences (host (F root seed) sign) v≤3:=
  ⟨width _ _ (core_width root seed),degree _ _ (core_degree root seed)⟩

theorem core_names_le:
    Fintype.card (PermissionFileBounds.Name root K)≤lengthSum (F root seed):=by
  let A:=template (K:=K) (HCSwitch.loopless N) root
  have names:Fintype.card (PermissionFileBounds.Name root K)=lengthSum A:=OccurrenceCycle.copy_count A
  have painted:lengthSum (sourceAt A (atPos A seed))=lengthSum A:=by
    simp only [lengthSum,sourceAt,List.map_ofFn,Function.comp_def,List.length_ofFn]
    exact congrArg List.sum (List.ofFn_getElem_eq_map A List.length)
  rw [names,←painted]
  change lengthSum _≤lengthSum (sourceAt A (atPos A seed)++OccurrenceCycle.implications A)
  simp [lengthSum]

theorem core_names_large (large:2≤N) (copies:0<K):
    N≤Fintype.card (PermissionFileBounds.Name root K):=by
  have n:N≤N*(N-1)*K:=
    (Nat.le_mul_of_pos_right _ (by omega:0<N-1)).trans
      (Nat.le_mul_of_pos_right _ copies)
  rw [OccurrenceCycle.copy_count]
  change N≤lengthSum (raw (HCSwitch.loopless N) root (fun _=>true) (fun _ _=>true))
  rw [occurrences_raw]
  have edge:Fintype.card (PermanentEncoding.Edge (HCSwitch.loopless N))=N*(N-1):=CopyCuts.edge_card
  rw [edge]
  omega

end Paper7.OrdinaryMenuCore.Padded
#print axioms Paper7.OrdinaryMenuCore.Padded.physical_arity
#print axioms Paper7.OrdinaryMenuCore.Padded.core_names_large
