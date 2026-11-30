import Paper7.AlgebraPermissionScopeSmoothing
import Paper7.AlgebraPermissionFilePins
import Paper7.AlgebraPermissionCycleMonomials
import Paper7.AlgebraPermissionInputEnumerator
import Paper7.HamiltonianFamily

/-! The positive-only marking of all availability choices. A
Hamiltonian-containing assignment has degree N exactly when its
selected arcs are that tour. The predicates read the physical CNF. -/
namespace Paper7.PermissionDecisionMonomials
open Finset MvPolynomial CopyCuts PermissionCycleMonomials PermissionWeightedScope PermissionScopeSmoothing
open HCSwitch HCPermissions OrdinaryPermissions HamiltonianFamily MatchingPermutation HamiltonianPolynomial
open PermissionZetaCounts
open scoped Classical BigOperators
noncomputable section
variable {N K:ℕ}(big:2≤N)
def mark {I:Type}(i:I)(b:Bool):Option I:=if b then some i else none
theorem marked {I:Type}[Fintype I][DecidableEq I](x:I→Bool):
    label mark univ x=BalancedFactors.indicator (selected x):=by
  rw [BalancedFactors.indicator_sum,selected,sum_filter]
  apply sum_congr rfl;intro i _;cases eq:x i <;> simp [token,mark]

def exact_ (x:Edge N→Bool):Prop:=∃f:Tour N,selected x=arcs big f
def accepts (x:Edge N→Bool):Prop:=∃f:Tour N,arcs big f⊆selected x
def tourEquiv:HC N≃Tour N:=(supportedEquiv (loopless N)).trans (permitted big).symm
theorem cells (z:HC N):selected z.val.val=arcs big (tourEquiv big z):=by
  ext e;rw [includes]
  change e∈univ.filter (fun a=>z.val.val a=true) ↔ _
  simp only [mem_filter,mem_univ,true_and]
  have eq:=selected_iff (PermanentEncoding.src (loopless N)) (PermanentEncoding.dst (loopless N))
    (PermanentEncoding.simple (loopless N)) z.val.val z.val.property e
  exact eq.symm.trans eq_comm

variable (root:Fin N)(copy:Fin K)
def hardSign (x:Edge N→Bool):PermissionFilePins.Input N K→Bool:=bits (fun e=>!(x e)) (fun e j=>if j=copy then x e else true)
def softSign (x:Edge N→Bool):PermissionFilePins.Input N K→Bool:=bits (fun _=>true) (fun e j=>if j=copy then x e else true)
theorem hard (x:Edge N→Bool):0<Fintype.card (model (PhysicalCells.F root (hardSign copy x))) ↔ exact_ big x:=by
  have eq:=only_one (loopless N) root copy x
  change 0<Fintype.card (model (immutable (loopless N) root (bits (fun e=>!(x e)) (fun e j=>if j=copy then x e else true)))) ↔ _
  rw [eq]
  have iff_:(∃q:HC N,q.val.val=x) ↔ exact_ big x:=by
    constructor
    · rintro ⟨q,rfl⟩;exact ⟨_,cells big q⟩
    · rintro ⟨f,shape⟩;let q:HC N:=(tourEquiv big).symm f
      refine ⟨q,selected_injective ?_⟩
      rw [cells,shape];exact congrArg (arcs big) ((tourEquiv big).apply_symm_apply f)
  split <;> simp_all
theorem soft (x:Edge N→Bool):0<Fintype.card (model (PhysicalCells.F root (softSign copy x))) ↔ accepts big x:=by
  have eq:=full_cube (loopless N) root (fun _=>copy) x
  change 0<Fintype.card (model (immutable (loopless N) root (bits (fun _=>true) (fun e j=>if j=copy then x e else true)))) ↔ _
  rw [eq,Fintype.card_pos_iff];constructor
  · rintro ⟨⟨q,live⟩⟩
    refine ⟨tourEquiv big q,?_⟩;rw [←cells];intro e h
    exact mem_filter.mpr ⟨mem_univ _,live e (mem_filter.mp h).2⟩
  · rintro ⟨f,live⟩;let q:HC N:=(tourEquiv big).symm f
    have eq':selected q.val.val=arcs big f:=(cells big q).trans (congrArg (arcs big) ((tourEquiv big).apply_symm_apply _))
    refine ⟨q,fun e he=>?_⟩
    exact (mem_filter.mp (live (eq' ▸ (mem_filter.mpr ⟨mem_univ e,he⟩:e∈selected q.val.val)))).2

theorem tour_pattern (f:Tour N):∃x:Edge N→Bool,selected x=arcs big f:=by
  refine ⟨fun e=>decide (e∈arcs big f),?_⟩;ext e;simp [selected]

theorem hard_support (m:PermissionCycleMonomials.Mon N):
    (∃x,exact_ big x ∧ label mark univ x=m) ↔ m∈family big:=by
  rw [member];constructor
  · rintro ⟨x,⟨f,eq⟩,h⟩
    rw [marked,eq] at h;exact ⟨f,h⟩
  · rintro ⟨f,rfl⟩;obtain ⟨x,eq⟩:=tour_pattern big f
    exact ⟨x,⟨f,eq⟩,by rw [marked,eq];rfl⟩

theorem degree_slice (x:Edge N→Bool)(deg:(label mark univ x).degree=N):
    accepts big x↔exact_ big x:=by
  rw [marked,BalancedFactors.indicator_degree] at deg
  constructor
  · rintro ⟨f,h⟩;have card:(arcs big f).card=N:=by simp [arcs]
    exact ⟨f,(eq_of_subset_of_card_le h (deg.trans card.symm).le).symm⟩
  · rintro ⟨f,hw⟩;exact ⟨f,hw.symm.le⟩

#print axioms marked
#print axioms hard
#print axioms soft
#print axioms degree_slice
end
end Paper7.PermissionDecisionMonomials
