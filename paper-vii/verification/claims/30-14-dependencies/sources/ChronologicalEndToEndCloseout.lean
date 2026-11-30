import ChronologicalModelEquiv
import CertifiedFiberExact
import ChronologicalActualDispatch
import ChronologicalPublicSchedule
import NativeOrderedSemantics
import ChronologicalActualProtocol
import ChronologicalCanonicalGeometry
set_option maxHeartbeats 2200000

-- immutable concatenation slice: ChronologicalSelectionLaw

/-! Semantic least-real-owner result of the exact physical scan over
the canonical range of original signed occurrence ordinals. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalFrontend CertifiedFiberTape

def literalOwner (q : SignedThree) (i : Fin (total q.cnf)) : Fin q.n :=
  owner q.cnf ((numbering q.cnf).symm i)

def scan (q : SignedThree) (v : Fin q.n) (lower : Nat) : Job :=
  ⟨q,List.range (total q.cnf),fun _ hk=>List.mem_range.mp hk,v,lower⟩

theorem scan_size (q : SignedThree) (v : Fin q.n) (lower : Nat) :
    h (scan q v lower)=total q.cnf := List.length_range

theorem actual_hit (q : SignedThree) (v : Fin q.n) (lower : Nat)
    (i : Fin (h (scan q v lower)+1)) (fit : i.val<h (scan q v lower)) :
    selectorMask (scan q v lower) i=true ↔
      lower ≤ i.val ∧ literalOwner q ⟨i.val,by simpa only [scan_size] using fit⟩=v := by
  let z := scan q v lower
  let a : FiberMatchTape.Inside h := ⟨⟨z,i⟩,fit⟩
  let ri : Fin (total q.cnf) := ⟨i.val,by simpa only [scan_size] using fit⟩
  have loc : (reader a).number=ri := by
    apply Fin.ext
    change (List.range (total q.cnf))[i.val]'fit=i.val
    exact List.getElem_range _
  have observed : ownerAt a = (literalOwner q ri).val := by
    change (owner q.cnf ((numbering q.cnf).symm (reader a).number)).val=_
    rw [loc]
    rfl
  unfold selectorMask FiberMatchTape.mask
  rw [dif_pos fit]
  change decide (lower ≤ i.val ∧ ownerAt a=v.val)=true ↔ _
  simp only [observed,decide_eq_true_eq,Fin.ext_iff]
  rfl

theorem real_or_wrap (q : SignedThree) (v : Fin q.n) (lower : Nat) :
    let z := scan q v lower
    (result z=v.val ∧ ∀e : Fin (total q.cnf),literalOwner q e=v→e.val<lower) ∨
    (∃e : Fin (total q.cnf), result z=q.n+e.val ∧ lower ≤ e.val ∧ literalOwner q e=v ∧
      ∀a : Fin (total q.cnf), lower ≤ a.val→literalOwner q a=v→e.val ≤ a.val) := by
  intro z
  have hit := FiberMatchTape.first_is_least h (fun a : Job=>a.wanted.val) Job.lower ownerAt z
  change selectorMask z (first z)=true ∧
    (∀i,selectorMask z i=true→(first z).val ≤ i.val) at hit
  by_cases fit : (first z).val<h z
  · have fit_ : (first z).val<total q.cnf := fit.trans_le (Nat.le_of_eq (scan_size q v lower))
    let e : Fin (total q.cnf) := ⟨(first z).val,fit_⟩
    obtain ⟨ok,eq⟩ := (actual_hit q v lower (first z) fit).mp hit.1
    refine Or.inr ⟨e,?_,ok,eq,?_⟩
    · rw [result,dif_pos fit]
      change q.n+(List.range (total q.cnf))[(first z).val]'fit=q.n+e.val
      rw [List.getElem_range]
    · intro a ok_a own_a
      let i : Fin (h z+1) := ⟨a.val,by have := a.isLt; rw [scan_size];omega⟩
      have fi : i.val<h z := by change a.val<h (scan q v lower); rw [scan_size]; exact a.isLt
      exact hit.2 i ((actual_hit q v lower i fi).mpr ⟨ok_a,own_a⟩)
  · refine Or.inl ⟨dif_neg fit,?_⟩
    intro e owns
    by_contra impossible
    let i : Fin (h z+1) := ⟨e.val,by have := e.isLt; rw [scan_size];omega⟩
    have fi : i.val<h z := by change e.val<h (scan q v lower); rw [scan_size]; exact e.isLt
    have low : lower ≤ e.val := Nat.le_of_not_lt impossible
    have le_ := hit.2 i ((actual_hit q v lower i fi).mpr ⟨show lower ≤ i.val from low,owns⟩)
    omega

#print axioms actual_hit
#print axioms real_or_wrap
end Paper7.DiagonalCompose.ChronologicalConcrete

-- immutable concatenation slice: ChronologicalLeastCycles

/-! Generic directed-cycle closure from a least-larger same-owner successor.
This handles size-one/unused fibers by immediate wrap. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open Paper7.DiagonalCompose.MeasuredEdges

structure LeastLaw (q : SignedThree) : Prop where
  owner_same : ∀i,ownerId q (step q i)=ownerId q i
  advance : ∀i,step q i=rootId q (ownerId q i) ∨ i.val<(step q i).val
  least : ∀i j,ownerId q i=ownerId q j → i.val<j.val →
    i.val<(step q i).val ∧ (step q i).val ≤ j.val

theorem owner_root_le (q : SignedThree) (i : Carrier q) :
    (rootId q (ownerId q i)).val ≤ i.val := by
  change (ownerId q i).val ≤ i.val
  unfold ownerId
  split
  · exact Nat.le_refl i.val
  · rename_i h
    exact Nat.le_trans (Nat.le_of_lt (Fin.isLt _)) (Nat.le_of_not_lt h)

theorem route_up (q : SignedThree) (L : LeastLaw q) (j : Carrier q)
    (i : Carrier q) (owner_eq : ownerId q i=ownerId q j) (le : i.val ≤ j.val) :
    ∃k,(step q)^[k] i=j := by
  let P (m : Nat) : Prop := ∀i : Carrier q,
    ownerId q i=ownerId q j → i.val ≤ j.val → j.val-i.val=m → ∃k,(step q)^[k] i=j
  have campaign : ∀m,P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i eq le gap
      by_cases same : i.val=j.val
      · exact ⟨0,Fin.ext same⟩
      · have advance := L.least i j eq (by omega)
        let i' := step q i
        let d := j.val-i'.val
        have less : d<m := by dsimp [d,i'];omega
        obtain ⟨k,hk⟩ := ih d less i' ((L.owner_same i).trans eq) advance.2 rfl
        exact ⟨k+1,(Function.iterate_succ_apply (step q) k i).trans hk⟩
  exact campaign _ i owner_eq le rfl

theorem route_wrap (q : SignedThree) (L : LeastLaw q) (i : Carrier q) :
    ∃k,(step q)^[k] i=rootId q (ownerId q i) := by
  let P (m : Nat) := ∀i : Carrier q,
    (q.n+PermissionDiagonalOrder.total q.cnf)-i.val=m →
    ∃k,(step q)^[k] i=rootId q (ownerId q i)
  have campaign : ∀m,P m := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro i gap
      rcases L.advance i with wrap|higher
      · exact ⟨1,wrap⟩
      · let i' := step q i
        let d := q.n+PermissionDiagonalOrder.total q.cnf-i'.val
        have less : d<m := by have hi:=i'.isLt; dsimp [d,i']; omega
        obtain ⟨k,hk⟩ := ih d less i' rfl
        refine ⟨k+1,(Function.iterate_succ_apply (step q) k i).trans ?_⟩
        exact hk.trans (congrArg (rootId q) (L.owner_same i))
  exact campaign _ i rfl

theorem cycles_from_least (q : SignedThree) (L : LeastLaw q) : FiberCycles q where
  own := L.owner_same
  fromRoot i := route_up q L i (rootId q (ownerId q i)) (root_owner q _) (owner_root_le q i)
  toRoot := route_wrap q L

#print axioms route_up
#print axioms route_wrap
#print axioms cycles_from_least
end Paper7.DiagonalCompose.ChronologicalConcrete

-- immutable concatenation slice: ChronologicalPhysicalModels

/-! The physical successor chooses the least surviving owner occurrence;
only transcript-free ordinal arithmetic is used in the cycle proof. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF CNFCloning PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical
open Paper7.DiagonalFrontend

def lowerOf (q : SignedThree) (i : Carrier q) : Nat :=
  if i.val<q.n then 0 else i.val-q.n+1

def rankCopy (q : SignedThree) (r : Fin (total q.cnf)) : Carrier q :=
  ⟨q.n+r.val,by have h:=r.isLt;omega⟩

theorem owner_rank (q : SignedThree) (r : Fin (total q.cnf)) :
    ownerId q (rankCopy q r)=literalOwner q r := by
  have h : copyId q ((numbering q.cnf).symm r)=rankCopy q r := by
    apply Fin.ext
    change q.n+(numbering q.cnf ((numbering q.cnf).symm r)).val=q.n+r.val
    rw [Equiv.apply_symm_apply]
  rw [←h,copy_owner]
  rfl

theorem physical_step (q : SignedThree) (i : Carrier q) :
    (step q i).val=CertifiedFiberTape.result (scan q (ownerId q i) (lowerOf q i)) := by
  let a : CloneRequest := ⟨q,i⟩
  by_cases r : i.val<q.n
  · have root_ : isRoot a=true := decide_eq_true r
    change ChronologyPhysical.next a=_
    rw [ChronologyPhysical.next,dif_pos root_,lowerOf,if_pos r,ownerId,dif_pos r]
    rfl
  · have copy_ : isRoot a=false := decide_eq_false r
    change ChronologyPhysical.next a=_
    rw [ChronologyPhysical.next,dif_neg (Bool.eq_false_iff.mp copy_),lowerOf,if_neg r,ownerId,dif_neg r]
    let t := copyJob ⟨a,copy_⟩
    have len : i.val-q.n<(List.range (total q.cnf)).length := by
      rw [List.length_range]
      have ib := i.isLt
      omega
    have at_ : (CopySuccessorTape.currentOrdinal t).val=i.val-q.n := by
      change (List.range (total q.cnf))[i.val-q.n]'len=i.val-q.n
      exact List.getElem_range len
    have len' : i.val-q.n<total q.cnf := by simpa only [List.length_range] using len
    let dst : Fin (total q.cnf) := ⟨i.val-q.n,len'⟩
    have eq_ : CopySuccessorTape.currentOrdinal t=dst := Fin.ext at_
    change CertifiedFiberTape.result (CopySuccessorTape.dest t) =
      CertifiedFiberTape.result (scan q (owner q.cnf ((numbering q.cnf).symm dst)) (i.val-q.n+1))
    have same : CopySuccessorTape.owner t=owner q.cnf ((numbering q.cnf).symm dst) := by
      change owner q.cnf ((numbering q.cnf).symm (CopySuccessorTape.currentOrdinal t))=_
      rw [eq_]
    congr 1
    unfold CopySuccessorTape.dest scan
    rw [same]
    rfl

theorem step_low (q : SignedThree) (i : Carrier q) (r : Fin (total q.cnf))
    (from_ : lowerOf q i ≤ r.val) : i.val<(rankCopy q r).val := by
  change i.val<q.n+r.val
  unfold lowerOf at from_
  split at from_ <;> omega

theorem actual_least_law (q : SignedThree) : LeastLaw q := by
  have row (i : Carrier q) :
      (step q i=rootId q (ownerId q i) ∧
        ∀e : Fin (total q.cnf),literalOwner q e=ownerId q i → e.val<lowerOf q i) ∨
      (∃e : Fin (total q.cnf), step q i=rankCopy q e ∧
        lowerOf q i ≤ e.val ∧ literalOwner q e=ownerId q i ∧
        ∀r : Fin (total q.cnf), lowerOf q i ≤ r.val→literalOwner q r=ownerId q i→e.val ≤ r.val) := by
    have h:=real_or_wrap q (ownerId q i) (lowerOf q i)
    dsimp only at h
    rw [←physical_step q i] at h
    rcases h with ⟨w,miss⟩|⟨e,go,lo,keep,minimal⟩
    · exact Or.inl ⟨Fin.ext w,miss⟩
    · exact Or.inr ⟨e,Fin.ext go,lo,keep,minimal⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases row i with ⟨wrap,_⟩|⟨e,advance,_,keep,_⟩
    · rw [wrap,root_owner]
    · rw [advance,owner_rank,keep]
  · intro i
    rcases row i with ⟨wrap,_⟩|⟨e,advance,lo,_,_⟩
    · exact Or.inl wrap
    · exact Or.inr (advance.symm ▸ step_low q i e lo)
  · intro i j own h
    have jCopy : q.n ≤ j.val := by
      by_contra bad
      have hJ : j.val<q.n := by omega
      have hI : i.val<q.n := by omega
      have H := congrArg Fin.val own
      rw [ownerId,dif_pos hI,ownerId,dif_pos hJ] at H
      exact (Nat.ne_of_lt h) H
    let r : Fin (total q.cnf) := ⟨j.val-q.n,by have k:=j.isLt;omega⟩
    have at_j : j=rankCopy q r := by
      apply Fin.ext
      change j.val=q.n+(j.val-q.n)
      omega
    have keep : literalOwner q r=ownerId q i := by rw [←owner_rank,←at_j,own]
    have lo : lowerOf q i ≤ r.val := by
      unfold lowerOf
      split <;> dsimp [r] <;> omega
    rcases row i with ⟨_,miss⟩|⟨e,advance,small,_,minn⟩
    · exact False.elim (Nat.not_lt_of_ge lo (miss r keep))
    · constructor
      · rw [advance]
        exact step_low q i e small
      · rw [advance,at_j]
        exact Nat.add_le_add_left (minn r lo keep) _

theorem actual_fiber_cycles (q : SignedThree) : FiberCycles q :=
  cycles_from_least q (actual_least_law q)

theorem actual_models (q : SignedThree) :
    Fintype.card {x : Carrier q→Bool // Holds (concrete q) x}=
    Fintype.card {x : Fin q.n→Bool // Holds q.cnf x} :=
  exact_model_count q (actual_fiber_cycles q)

#print axioms physical_step
#print axioms actual_least_law
#print axioms actual_fiber_cycles
#print axioms actual_models
end Paper7.DiagonalCompose.ChronologicalConcrete

-- immutable concatenation slice: ChronologicalEntryAlignment

/-! Semantic row values of the actual raw dispatcher on the sender's
ordinal layout. Only geometric indexing of the canonical lists is assumed. -/
noncomputable section
set_option maxHeartbeats 1500000
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF PermissionDiagonalOrder
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical

theorem old_at_concrete (q : SignedThree) (j : Fin q.cnf.length)
    (c : Fin (concrete q).length) (val_ : c.val=j.val) :
    (concrete q)[c]=oldClause q j := by
  have front : c.val<(old q).length := by
    rw [val_]
    simpa only [old,List.length_ofFn] using j.isLt
  have left : (old q)[c.val]'front=oldClause q j := by
    unfold old
    rw [List.getElem_ofFn]
    congr 1
    exact Fin.ext val_
  change (old q++List.ofFn (cycle q))[c.val]=_
  rw [List.getElem_append_left front]
  exact left

theorem cycle_at_concrete (q : SignedThree) (j : Carrier q)
    (c : Fin (concrete q).length) (val_ : c.val=q.cnf.length+j.val) :
    (concrete q)[c]=cycle q j := by
  have back : (old q).length ≤ c.val := by rw [val_]; simp [old]
  have key : c.val-(old q).length=j.val := by rw [val_];simp [old]
  change (old q++List.ofFn (cycle q))[c.val]=_
  rw [List.getElem_append_right back,List.getElem_ofFn]
  congr 1
  exact Fin.ext key

theorem old_clause_signs (q : SignedThree) (j : Fin q.cnf.length) :
    (oldClause q j).map Prod.snd=q.cnf[j].map Prod.snd := by
  unfold oldClause
  rw [List.map_ofFn]
  exact List.ofFn_getElem_eq_map (q.cnf[j]) Prod.snd

theorem concrete_selector_signs (q : SignedThree) (c : Fin (concrete q).length) :
    RowSelector.signList (publicSourceJob q).1 (K q+c.val)=(concrete q)[c].map Prod.snd := by
  let j := (publicSourceJob q).1
  let v := K q+c.val
  have copies : RowSelector.copies j=K q := rfl
  have rawm : j.m=q.cnf.length := rfl
  by_cases belongs : c.val<q.cnf.length
  · let i : Fin q.cnf.length := ⟨c.val,belongs⟩
    have guard : RowSelector.original j v=true := by
      apply decide_eq_true
      change RowSelector.copies j ≤ v ∧ v<RowSelector.copies j+j.m
      dsimp [v];rw [copies,rawm];omega
    unfold RowSelector.signList
    rw [dif_pos guard,old_at_concrete q i c rfl,old_clause_signs q i]
    let u : Fin j.m := ⟨v-RowSelector.copies j,by
      have H : RowSelector.copies j ≤ v ∧ v<RowSelector.copies j+j.m := of_decide_eq_true guard
      omega⟩
    change j.F[u].map Prod.snd=q.cnf[i].map Prod.snd
    have eq : u=i := by
      apply Fin.ext
      change K q+c.val-RowSelector.copies j=c.val
      rw [copies]
      omega
    exact congrArg (fun c : Fin j.m=>j.F[c].map Prod.snd) eq
  · have guard : ¬RowSelector.original j v=true := by
      intro h
      have b := of_decide_eq_true h
      change RowSelector.copies j ≤ v ∧ v<RowSelector.copies j+j.m at b
      dsimp [v] at b
      rw [copies,rawm] at b
      omega
    have sz : c.val<q.cnf.length+(q.n+total q.cnf) := c.isLt.trans_le (Nat.le_of_eq (shapes q).1)
    let i : Carrier q := ⟨c.val-q.cnf.length,by omega⟩
    have loc : c.val=q.cnf.length+i.val := by dsimp [i];omega
    unfold RowSelector.signList
    rw [dif_neg guard,cycle_at_concrete q i c loc]
    rfl

#print axioms old_at_concrete
#print axioms cycle_at_concrete
#print axioms old_clause_signs
#print axioms concrete_selector_signs
end Paper7.DiagonalCompose.ChronologicalConcrete

namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF PermissionDiagonalOrder PermissionDiagonalOriginal NativeDfsActive.Direct
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical

theorem left_size_selector (q : SignedThree) :
    RowSelector.leftSize (publicSourceJob q).1=vc q := by
  change (q.n+total q.cnf)+(q.cnf.length+(q.n+total q.cnf))=
    (q.n+total q.cnf)+q.cnf.length+(q.n+total q.cnf)
  omega

theorem left_selector (q : SignedThree) (v : Fin (vc q)) :
    RowSelector.right (publicSourceJob q).1 v.val=false ∧
    RowSelector.activity (publicSourceJob q).1 v.val=decide (K q ≤ v.val) := by
  let j := (publicSourceJob q).1
  have lt : v.val < RowSelector.leftSize j := by rw [left_size_selector]; exact v.isLt
  have a : RowSelector.right j v.val=false := decide_eq_false (Nat.not_le.mpr lt)
  refine ⟨a,?_⟩
  change RowSelector.activity j v.val=decide (K q ≤ v.val)
  unfold RowSelector.activity
  have off : ¬RowSelector.right j v.val=true := by rw [a]; exact Bool.false_ne_true
  rw [if_neg off]
  unfold RowSelector.clause
  change decide (K q ≤ v.val ∧ v.val<RowSelector.leftSize j)=_
  simp only [lt,and_true]

theorem right_selector (q : SignedThree) (v : Fin (hc q)) :
    RowSelector.right (publicSourceJob q).1 (vc q+v.val)=true ∧
    RowSelector.activity (publicSourceJob q).1 (vc q+v.val)=decide (0<v.val) := by
  let j := (publicSourceJob q).1
  have lt : RowSelector.leftSize j ≤ vc q+v.val := by rw [left_size_selector]; omega
  have a : RowSelector.right j (vc q+v.val)=true := decide_eq_true lt
  refine ⟨a,?_⟩
  change RowSelector.activity j (vc q+v.val)=decide (0<v.val)
  unfold RowSelector.activity
  have size : RowSelector.leftSize j=vc q := left_size_selector q
  rw [if_pos a,size]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

private theorem canonical_left_eq {V : Type} [Fintype V] {G : CNF V} {g : NativeDfsActive.OriginalGraph}
    (cert : OrderedSemantics.CanonicalLists G g) (J : Nat) (full : Bool)
    (v : Fin g.V) (bits : List Bool) (l : Nat) :
    OrderedSemantics.entry cert J full (Fin.castAdd g.H v) bits l =
      match cert.left v with
      | .inl _=>if bits.isEmpty then 2 else if Dispatch.variableOK bits then 1 else 0
      | .inr c=>if Dispatch.clauseOK bits (G[c].map Prod.snd) then 1 else 0 := by
  unfold OrderedSemantics.entry
  rw [Fin.addCases_left]
  rfl

private theorem canonical_right_eq {V : Type} [Fintype V] {G : CNF V} {g : NativeDfsActive.OriginalGraph}
    (cert : OrderedSemantics.CanonicalLists G g) (J : Nat) (full : Bool)
    (v : Fin g.H) (bits : List Bool) (l : Nat) :
    OrderedSemantics.entry cert J full (Fin.natAdd g.V v) bits l =
      match cert.right v with
      | .inl _=>((padScale G J g.p full : Int) : FinitePrecision.Word g.p)
      | .inr _=>(((PermissionUniversalPath.mat^(J+1)) (OrdinaryMenuProbe.SlotSpins.spin bits 0)
        (OrdinaryMenuProbe.SlotSpins.spin bits 1) : Int) : FinitePrecision.Word g.p) := by
  unfold OrderedSemantics.entry
  rw [Fin.addCases_right]
  rfl

set_option linter.unusedSimpArgs false in
theorem exact_entry_alignment (q : SignedThree) (p H dt : Nat) (full : Bool)
    (cert : OrderedSemantics.CanonicalLists (concrete q) (ChronologyPhysical.graph p H dt full q))
    (leftNum : ∀v, v.val=match cert.left v with
      | .inl u=>u.val
      | .inr c=>K q+c.val)
    (rightZero : ∀v, cert.right v=.inl () ↔ v.val=0) :
    exactEntry p H dt full q=OrderedSemantics.entry cert (q.n+1) full := by
  let j := (publicSourceJob q).1
  let S := CP131.DiagonalRaw.actual q.cnf p H dt full
  let w := nominalWidth q p H dt full
  let J := q.n+1
  let G := concrete q
  have all_ := same_public_header q p H dt full
  have width_ := congrArg CP131.DiagonalRaw.Header.width all_
  have dk : S.d=q.n+2 := rfl
  have twos : S.twos=k₀ G J := congrArg CP131.DiagonalRaw.Header.twos all_
  have fives : S.fives=b₅ G J := congrArg CP131.DiagonalRaw.Header.fives all_
  have threes : S.threes=(if full then PermissionDiagonalProbe.exterior G J w+b₃ G J w else b₃ G J w) := by
    change w=PermissionDiagonalSource.sourceWidth G J p H dt at width_
    rw [width_]
    exact congrArg CP131.DiagonalRaw.Header.threes all_
  funext i bits l
  refine Fin.addCases (motive:=fun v=>exactEntry p H dt full q v bits l=
    OrderedSemantics.entry cert J full v bits l) ?_ ?_ i
  · intro v
    refine Eq.trans ?_ (canonical_left_eq cert J full v bits l).symm
    have tags := left_selector q v
    rcases flag : cert.left v with u|c
    · have vlt : v.val<K q := by
        have m := leftNum v
        rw [flag] at m
        rw [m]
        exact u.isLt
      change Dispatch.coefficient S.width S.d S.twos S.threes S.fives
        (RowSelector.right j v.val) (RowSelector.activity j v.val) bits (RowSelector.signList j v.val)=_
      rw [tags.1,tags.2,decide_eq_false (Nat.not_le.mpr vlt)]
      simp only [Dispatch.coefficient,Bool.false_eq_true,if_false,OrderedSemantics.entry,
        Fin.addCases_left,flag]
    · have num : v.val=K q+c.val := by
        have m := leftNum v
        rw [flag] at m
        exact m
      have ge : K q ≤ v.val := by omega
      change Dispatch.coefficient S.width S.d S.twos S.threes S.fives
        (RowSelector.right j v.val) (RowSelector.activity j v.val) bits (RowSelector.signList j v.val)=_
      rw [tags.1,tags.2,decide_eq_true ge]
      have sign : RowSelector.signList j v.val=G[c].map Prod.snd := by
        rw [num]
        exact concrete_selector_signs q c
      simp only [Dispatch.coefficient,Bool.false_eq_true,if_false,if_true,OrderedSemantics.entry,
        Fin.addCases_left,flag,sign]
      all_goals rfl
  · intro v
    refine Eq.trans ?_ (canonical_right_eq cert J full v bits l).symm
    have tags := right_selector q v
    rcases flag : cert.right v with a|c
    · cases a
      have zero : v.val=0 := (rightZero v).mp flag
      change Dispatch.coefficient S.width S.d S.twos S.threes S.fives
        (RowSelector.right j (vc q+v.val)) (RowSelector.activity j (vc q+v.val))
        bits (RowSelector.signList j (vc q+v.val))=_
      rw [tags.1,tags.2,zero,decide_eq_false (Nat.lt_irrefl 0)]
      simp only [Dispatch.coefficient,if_true,Bool.false_eq_true,if_false,OrderedSemantics.entry,
        Fin.addCases_right,flag,twos,threes,fives,padScale]
      all_goals rfl
    · have pos : 0<v.val := by
        by_contra impossible
        have a := (rightZero v).mpr (by omega)
        rw [flag] at a
        cases a
      change Dispatch.coefficient S.width S.d S.twos S.threes S.fives
        (RowSelector.right j (vc q+v.val)) (RowSelector.activity j (vc q+v.val))
        bits (RowSelector.signList j (vc q+v.val))=_
      rw [tags.1,tags.2,decide_eq_true pos]
      simp only [Dispatch.coefficient,if_true,flag,dk,J]

def row_law_from_geometry (q : SignedThree) (p H dt : Nat) (full : Bool)
    (cert : OrderedSemantics.CanonicalLists (concrete q) (ChronologyPhysical.graph p H dt full q))
    (leftNum : ∀v, v.val=match cert.left v with | .inl u=>u.val | .inr c=>K q+c.val)
    (rightZero : ∀v, cert.right v=.inl () ↔ v.val=0) :
    OrderedRows (exactProblem p H dt full q)
      (compactWordNet (concrete q) (q.n+1) (exactProblem p H dt full q).g.p full) := by
  have he:=exact_entry_alignment q p H dt full cert leftNum rightZero
  have hP : exactProblem p H dt full q=OrderedSemantics.problem cert (q.n+1) full := by
    unfold exactProblem OrderedSemantics.problem
    rw [he]
  have law := OrderedSemantics.canonical_rows cert (q.n+1) full
  have transfer (h : Problem) (hh : h=OrderedSemantics.problem cert (q.n+1) full) :
      OrderedRows h (compactWordNet (concrete q) (q.n+1) h.g.p full) := by
    subst h
    exact law
  exact transfer _ hP

#print axioms left_size_selector
#print axioms left_selector
#print axioms right_selector
#print axioms exact_entry_alignment
#print axioms row_law_from_geometry
end Paper7.DiagonalCompose.ChronologicalConcrete

-- immutable concatenation slice: ChronologicalSynthesis

/-! Complete physical components from the bare source with only the
source-layout isomorphisms left as proof objects. No advice tapes or
prepared data are added to the machine's input. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF NativeDfsControl NativeDfsControl.Files
open NativeDfsActive.Direct
open CircuitLanguages Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical

def geometry_requirement (q : SignedThree) (p H dt : Nat) (full : Bool) : Prop :=
  ∃ cert : OrderedSemantics.CanonicalLists (concrete q) (ChronologyPhysical.graph p H dt full q),
    (∀v, v.val=match cert.left v with | .inl u=>u.val | .inr c=>K q+c.val) ∧
    (∀v,cert.right v=.inl () ↔ v.val=0)

theorem one_run_with_geometry (p H dt : Nat) (full : Bool)
    (layout : ∀q,geometry_requirement q p H dt full) :
    ∃Z : Decider, ∃o : Fin Z.k, ∃c a C e U u B b : Nat, ∀q,
      let h := exactProblem p H dt full q
      let hdr := ChronologicalCount.header (concrete q) q.n h.g.p full
      let P := U*((signedBytes q).length+1)^u
      let Q := B*((pair h.source hdr.bytes).length+h.g.p+1)^b
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃t ≤ P+1+Q+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1) (normalCount q) [])) t (max P (Q+(S+256*T))) :=
  one_actual_run p H dt full actual_fiber_cycles fun q=>by
    let cert := Classical.choose (layout q)
    have h := Classical.choose_spec (layout q)
    exact row_law_from_geometry q p H dt full cert h.1 h.2

#print axioms one_run_with_geometry
end Paper7.DiagonalCompose.ChronologicalConcrete

-- immutable concatenation slice: ChronologicalFullEndToEnd

/-! Ordinary bare-input end-to-end execution for the explicitly chosen
chronological clone. The additive clock is for the actual Direct
enumerator, not the optional recursive interpolation clock. -/
noncomputable section
namespace Paper7.DiagonalCompose.ChronologicalConcrete
open DefinitionalCNF NativeDfsControl NativeDfsControl.Files
open NativeDfsActive.Direct
open CircuitLanguages Preparation ReductionLanguages
open Paper7.DiagonalCompose.MeasuredEdges
open Paper7.DiagonalCompose.MeasuredEdges.ChronologyPhysical

theorem raw_signed_end_to_end (p H dt : Nat) (full : Bool) :
    ∃Z : Decider, ∃o : Fin Z.k, ∃c a C e U u B b : Nat, ∀q,
      let h := exactProblem p H dt full q
      let hdr := ChronologicalCount.header (concrete q) q.n h.g.p full
      let P := U*((signedBytes q).length+1)^u
      let Q := B*((pair h.source hdr.bytes).length+h.g.p+1)^b
      let S := C*(h.source.length+1)^e
      let T := c*(Dispatch.peakRequest h+1)^a
      ∃t ≤ P+1+Q+(2^h.g.E+1)*(S+784*(h.g.V+h.g.H+1)*T),
        FileCall.Returns Z o (Fields.word (signedBytes q))
          (Fields.word (BitStream.low (q.n+1) (normalCount q) [])) t (max P (Q+(S+256*T))) :=
  one_run_with_geometry p H dt full fun q=>
    ⟨ChronologicalWire.canonical p H dt full q,ChronologicalWire.left_index q,ChronologicalWire.right_zero q⟩

#print axioms raw_signed_end_to_end
end Paper7.DiagonalCompose.ChronologicalConcrete
