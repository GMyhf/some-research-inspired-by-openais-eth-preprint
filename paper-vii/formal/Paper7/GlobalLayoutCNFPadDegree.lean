import Paper7.GlobalLayoutCNFPadded
import Paper7.NormalBarrierCircuitDegree

/-! The positive fillers add one occurrence to each fresh name and none
to any old name. Their assignment extensions are unique. -/
noncomputable section
namespace Paper7.GlobalLayout.CNFPadded
open DefinitionalCNF CNFCloning CNFPorts PermissionExposedNamedFile NativeValueOracle
open scoped BigOperators Classical

theorem leftNe {n k:ℕ} (i:Fin n) (j:Fin k):Fin.castAdd k i≠Fin.natAdd n j:=by
  intro eq;have h:=congrArg Fin.val eq;change i.val=n+j.val at h;omega

theorem renamedCount {n k:ℕ} (F:CNF (Fin n)) (v:Fin (n+k)):
    CNFCloning.occurrences (rename (Fin.castAdd k) F) v=F.flatten.countP (fun l=>decide (Fin.castAdd k l.1=v)):=by
  unfold CNFCloning.occurrences rename;rw [←List.map_flatten,List.countP_map];rfl

theorem unitCount {n k:ℕ} (v:Fin (n+k)):
    CNFCloning.occurrences (tail_ n k) v=∑j:Fin k,if Fin.natAdd n j=v then 1 else 0:=by
  simp only [CNFCloning.occurrences,tail_,List.countP_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_apply,
    List.countP_cons,List.countP_nil,zero_add,decide_eq_true_eq]

theorem degree (p:Form) (k:ℕ) (old:∀i,Fintype.card (Fiber p.val.F i)≤3) (v:Fin (p.val.n+k)):
    Fintype.card (Fiber (padded p.val.F k) v)≤3:=by
  rw [NormalBarrier.CircuitOrdinary.occurrences_card,padded,occurrences_append,renamedCount,unitCount]
  refine Fin.addCases (fun i=>?_) (fun j=>?_) v
  · have eq_:=old i;rw [NormalBarrier.CircuitOrdinary.occurrences_card] at eq_
    simpa only [Fin.castAdd_inj,ne_eq,(leftNe i _).symm,if_false,Finset.sum_const_zero,Nat.add_zero] using eq_
  · have miss:(p.val.F.flatten.countP (fun x=>decide (Fin.castAdd k x.1=Fin.natAdd p.val.n j)))=0:=
        List.countP_eq_zero.mpr (fun x _=>by simp [leftNe])
    rw [miss,Nat.zero_add]
    have inj:Function.Injective (Fin.natAdd p.val.n:Fin k→_):=by intro a b h;apply Fin.ext;have eq:=congrArg Fin.val h;exact Nat.add_left_cancel eq
    simp only [inj.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true];decide

theorem meaning {n:ℕ} (F:CNF (Fin n)) (k:ℕ) (z:Fin (n+k)→Bool):
    Holds (padded F k) z ↔ Holds F (z∘Fin.castAdd k) ∧ ∀j:Fin k,z (Fin.natAdd n j)=true:=by
  rw [padded,holds_append,holds_rename];exact and_congr_right (fun _=>FixedDensity.membership z)

def models {n:ℕ} (F:CNF (Fin n)) (k:ℕ):OrdinaryPermissions.model (padded F k)≃OrdinaryPermissions.model F where
  toFun z:=⟨z.val∘Fin.castAdd k,((meaning F k z.val).mp z.property).1⟩
  invFun x:=⟨Fin.append x.val (fun _:Fin k=>true),(meaning F k _).mpr (by
      exact ⟨by simpa only [Function.comp_def,Fin.append_left] using x.property,fun j=>Fin.append_right ..⟩)⟩
  left_inv z:=by
    apply Subtype.ext;funext i
    refine Fin.addCases (fun j=>?_) (fun j=>?_) i
    · exact Fin.append_left (z.val∘Fin.castAdd k) (fun _:Fin k=>true) j
    · exact (Fin.append_right (z.val∘Fin.castAdd k) (fun _:Fin k=>true) j).trans (((meaning F k z.val).mp z.property).2 j).symm
  right_inv x:=by apply Subtype.ext;funext i;exact Fin.append_left x.val (fun _:Fin k=>true) i

end Paper7.GlobalLayout.CNFPadded
#print axioms Paper7.GlobalLayout.CNFPadded.degree
#print axioms Paper7.GlobalLayout.CNFPadded.models
