import ChronologicalOwnCount
import ChronologySuccessorBound

/-! Concrete chronological CNF attached to the actual successor.
Only the finite-fiber coverage obligation remains for the model bijection. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical

abbrev Carrier (q : SignedThree) := Fin (q.n+total q.cnf)

def rootId (q : SignedThree) (v : Fin q.n) : Carrier q := ⟨v.val,by have h:=v.isLt;omega⟩
def copyId (q : SignedThree) (p : Position q.cnf) : Carrier q :=
  ⟨q.n+(numbering q.cnf p).val,by have h:=(numbering q.cnf p).isLt;omega⟩

def ownerId (q : SignedThree) (i : Carrier q) : Fin q.n :=
  if h:i.val<q.n then ⟨i.val,h⟩
  else owner q.cnf ((numbering q.cnf).symm ⟨i.val-q.n,by have ht:=i.isLt;omega⟩)

def step (q : SignedThree) (i : Carrier q) : Carrier q :=
  ⟨next ⟨q,i⟩,next_bound ⟨q,i⟩⟩

def oldClause (q : SignedThree) (c : Fin q.cnf.length) : Clause (Carrier q) :=
  List.ofFn (fun j : Fin q.cnf[c].length=>(copyId q ⟨c,j⟩,q.cnf[c][j].2))

def old (q : SignedThree) : CNF (Carrier q) := List.ofFn (oldClause q)

def cycle (q : SignedThree) (i : Carrier q) : Clause (Carrier q) :=
  [(i,false),(step q i,true)]

def concrete (q : SignedThree) : CNF (Carrier q) := old q ++ List.ofFn (cycle q)

theorem root_owner (q : SignedThree) (v : Fin q.n) : ownerId q (rootId q v)=v := by
  have hr : (rootId q v).val<q.n := v.isLt
  rw [ownerId,dif_pos hr]
  apply Fin.ext
  rfl

theorem copy_owner (q : SignedThree) (p : Position q.cnf) :
    ownerId q (copyId q p)=owner q.cnf p := by
  have outside : ¬(copyId q p).val<q.n := by change ¬q.n+(numbering q.cnf p).val<q.n;omega
  rw [ownerId,dif_neg outside]
  have key : (⟨(copyId q p).val-q.n,by have h:=(copyId q p).isLt;omega⟩ : Fin (total q.cnf)) =
      numbering q.cnf p := by
    apply Fin.ext
    change q.n+(numbering q.cnf p).val-q.n=(numbering q.cnf p).val
    omega
  rw [key,Equiv.symm_apply_apply]

theorem shapes (q : SignedThree) :
    (concrete q).length=q.cnf.length+(q.n+total q.cnf) ∧
      total (concrete q)=total q.cnf+2*(q.n+total q.cnf) := by
  constructor
  · simp only [concrete,old,List.length_append,List.length_ofFn]
  · change ((old q++List.ofFn (cycle q)).map List.length).sum=_
    rw [List.map_append,List.sum_append]
    have h₁ : ((old q).map List.length).sum=total q.cnf := by
      rw [old,List.map_ofFn]
      have fun_ : List.length ∘ oldClause q = fun c : Fin q.cnf.length=>q.cnf[c].length := by
        funext c
        exact List.length_ofFn
      rw [fun_]
      exact congrArg List.sum (List.ofFn_getElem_eq_map q.cnf List.length)
    have h₂ : ((List.ofFn (cycle q)).map List.length).sum=2*(q.n+total q.cnf) := by
      have f : List.length ∘ cycle q = fun _ : Carrier q=>2 := rfl
      rw [List.map_ofFn,f,List.ofFn_const,List.sum_replicate]
      change (q.n+total q.cnf)*2=2*(q.n+total q.cnf)
      exact Nat.mul_comm ..
    rw [h₁,h₂]

theorem every_copy_used (q : SignedThree) : Function.Surjective (owner (concrete q)) := by
  intro i
  have hm : cycle q i∈concrete q := List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩))
  obtain ⟨c,hc,yes⟩:=List.mem_iff_getElem.mp hm
  let l : Fin (concrete q).length := ⟨c,hc⟩
  have w : (concrete q)[l]=cycle q i := yes
  have length_ : 0<(concrete q)[l].length := by rw [w]; change 0<2; decide
  let j : Fin (concrete q)[l].length := ⟨0,length_⟩
  have get? : (concrete q)[l][0]?=some (i,false) := by rw [w];rfl
  have use := List.getElem?_eq_getElem length_
  rw [get?] at use
  refine ⟨⟨l,j⟩,?_⟩
  exact congrArg Prod.fst (Option.some.inj use).symm
/-- The actual declared count n and parameter w remain the header's
outer dimensions; the occurrence field uses the real chronological
pre-padding count, including all self-loop tautologies. -/
theorem output_dimensions (q : SignedThree) (w : Nat) (full : Bool) :
    (ChronologicalCount.header (concrete q) q.n w full).p=w ∧
    (ChronologicalCount.header (concrete q) q.n w full).d=q.n+2 ∧
    (ChronologicalCount.header (concrete q) q.n w full).h=total q.cnf+2*(q.n+total q.cnf) ∧
    (ChronologicalCount.header (concrete q) q.n w full).n=q.n := by
  exact ⟨rfl,rfl,(measured (concrete q)).trans (shapes q).2,rfl⟩

#print axioms shapes
#print axioms root_owner
#print axioms copy_owner
#print axioms every_copy_used
#print axioms output_dimensions
end Paper7.DiagonalCompose.ChronologicalConcrete
