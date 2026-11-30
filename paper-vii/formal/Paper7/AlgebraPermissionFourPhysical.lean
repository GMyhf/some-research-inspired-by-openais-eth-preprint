import Paper7.AlgebraPermissionFourDeterminant
import Paper7.AlgebraPermissionBridgeChargedTerminal
import Paper7.AlgebraPermissionBridgeRing

/-! Recover the hard, soft and decision tables from the same replicated
ordinary CNF using a single positive permission per arc. The hard row
sets the negative pins to their required opposite values. -/
namespace Paper7.PermissionFourPhysical
open Finset HCSwitch CopyCuts PermissionFourTables PermissionFourDeterminant PermissionBridgeReach
  HamiltonianWitness MatchingPermutation PermanentEncoding PermissionBridgeCycles CycleCompletion
open scoped Classical
variable {N K k:ℕ}(S:Blocks (Fin k) (Fin N))(C:Fin N×Fin N→Bool)
  (root:Fin N)(copy:Fin K)

def graph (x y:Fin k→Bool)(e:CopyCuts.Edge N):Bool:=table S C x y e.val.1 e.val.2
def ports (x y:Fin k→Bool)(p:Port N K):Bool:=if p.2=copy then graph S C x y p.1 else true

theorem noLoop (x y:Fin k→Bool)(u:Fin N)(large:2≤N):table S C x y u u=false:=by
  letI:Nontrivial (Fin N):=Fintype.one_lt_card_iff_nontrivial.mp (by simpa using large)
  have no (z:Fin k→Bool):route S z u≠u:=fun h=>(route_spans S z).apply_ne Set.nontrivial_univ (Set.mem_univ _) h
  simp [table,no]

theorem graph_read (x y:Fin k→Bool)(large:2≤N):
    PermissionBridgeTerminal.originalGraph (ports S C copy x y)=table S C x y:=by
  funext u v;unfold PermissionBridgeTerminal.originalGraph
  split
  next ne=>apply Bool.eq_iff_iff.mpr;rw [decide_eq_true_eq];constructor
           · intro all;simpa only [ports,if_pos rfl,graph] using all copy
           · intro arc j;unfold ports;split;exact arc;rfl
  next same=>simp only [not_not] at same;subst v;exact (noLoop S C x y u large).symm

theorem soft (x y:Fin k→Bool)(large:2≤N):
    countCNF root (ports S C copy x y)=∏b,number (label S C b) (x b) (y b):=by
  have count:=PermissionCoreModels.count root (ports S C copy x y) (fun u v=>table S C x y u v=true)
  apply (count large _).trans (PermissionFourTables.soft S C x y)
  intro e;constructor
  · intro all;simpa only [ports,if_pos rfl,graph] using all copy
  · intro arc j;unfold ports;split;exact arc;rfl

noncomputable def hardCount (G:Graph (Fin N)):ℕ:=Fintype.card (OrdinaryPermissions.model
  (HCPermissions.immutable (loopless N) root (OrdinaryPermissions.bits
    (fun e=>!(G e.val.1 e.val.2)) (fun e j=>if j=copy then G e.val.1 e.val.2 else true))))

theorem pinned (G:Graph (Fin N))(large:2≤N)(diagonal:∀u,G u u=false):
    hardCount root copy G=if PermissionFourTables.hard G then 1 else 0:=by
  let D:=loopless N
  let z(e:PermanentEncoding.Edge D):=G e.val.1 e.val.2
  change Fintype.card (OrdinaryPermissions.model (HCPermissions.immutable D root (OrdinaryPermissions.bits (fun e=>!(z e)) (fun e j=>if j=copy then z e else true))))=_
  rw [Fintype.card_congr (HCPermissions.model_fixed D root _ _),HCPermissions.hard_count]
  have equivalence: (∃a:CycleSet (src D) (dst D),a.val.val=z) ↔ PermissionFourTables.hard G:=by
    letI:Nontrivial (Fin N):=Fintype.one_lt_card_iff_nontrivial.mp (by simpa using large)
    constructor
    · rintro ⟨a,eq⟩
      let f:Spanning (Fin N):=⟨perm (src D) (dst D) a.val.val a.val.property,a.property⟩
      refine ⟨f,fun u v=>?_⟩
      by_cases same:u=v
      · subst v;rw [diagonal];exact iff_of_false (by decide) (fun h=>f.property.apply_ne Set.nontrivial_univ (Set.mem_univ _) h)
      · let e:PermanentEncoding.Edge D:=⟨(u,v),decide_eq_true same⟩
        have sel:=selected_iff (src D) (dst D) (simple D) a.val.val a.val.property e
        exact ((congrArg (fun b=>b=true) (congrFun eq e)).symm ▸ sel.symm).trans eq_comm
    · rintro ⟨f,law⟩
      have ok:Allowed (src D) (dst D) f.val:=fun u=>⟨⟨(u,f.val u),decide_eq_true (Ne.symm (f.property.apply_ne Set.nontrivial_univ (Set.mem_univ _)))⟩,rfl,rfl⟩
      let g:=selection (src D) (dst D) f.val
      let cov:=selection_cover (src D) (dst D) (simple D) f.val ok
      let cyc:CycleSet (src D) (dst D):=⟨⟨g,cov⟩,(perm_selection (src D) (dst D) (simple D) f.val ok) ▸ f.property⟩
      refine ⟨cyc,funext (fun e=>Bool.eq_iff_iff.mpr ?_)⟩
      change decide (e.val.2=f.val e.val.1)=true ↔ G e.val.1 e.val.2=true
      rw [decide_eq_true_eq];exact eq_comm.trans (law _ _).symm
  rw [if_congr equivalence rfl rfl]

theorem hard (x y:Fin k→Bool)(large:2≤N)(mixed:∀b c,∃h j,label S C b h j=c):
    hardCount root copy (table S C x y)=if x=y then 1 else 0:=by
  rw [pinned _ _ _ large (fun u=>noLoop S C x y u large),exact_hard S C x y mixed]
  split <;> simp_all

theorem positive {n:ℕ}(f:Fin n→ℕ)(d:Bool):sample d (∏i,f i)=∏i,sample d (f i):=by
  cases d
  · rfl
  · by_cases zero:∃i,f i=0
    · obtain ⟨i,eq⟩:=zero
      rw [prod_eq_zero (mem_univ _) eq,prod_eq_zero (mem_univ i) (show sample true (f i)=0 by simp [eq,sample])]
      rfl
    · have pos(i:Fin n):0<f i:=Nat.pos_of_ne_zero (fun eq=>zero ⟨i,eq⟩)
      have p:=Finset.prod_pos (s:=univ) (fun i _=>pos i)
      simp [sample,p,pos]

noncomputable def matrix (d:Bool):Matrix (Fin k→Bool) (Fin k→Bool) ℤ:=
  fun x y=>(sample d (countCNF root (ports S C copy x y)):ℕ)

theorem determinant (d:Bool)(large:2≤N)(mixed:∀b c,∃h j,label S C b h j=c):
    (matrix S C root copy d).det=1:=by
  have eq:matrix S C root copy d=tensor (fun b=>local_ d (label S C b)):=by
    ext x y;simp only [matrix,soft S C root copy x y large,positive,tensor,local_,Nat.cast_prod]
  rw [eq];exact det_tensor _ (fun b=>det_one d _ (mixed b))

#print axioms graph_read
#print axioms pinned
#print axioms hard
#print axioms determinant
end Paper7.PermissionFourPhysical
