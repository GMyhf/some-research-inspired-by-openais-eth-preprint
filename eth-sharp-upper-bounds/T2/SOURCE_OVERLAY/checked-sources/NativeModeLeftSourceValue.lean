import NativeModeLeftCastFactor
import NativeModeFoundation
import NativeModeEndpointMembership

set_option autoImplicit false
noncomputable section
namespace SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
open Paper7 NativeModeJetResponse NativeDescriptorMonomials NativeSourceCount
open Menu (Wires)
open scoped BigOperators

theorem left_valid_encoded (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    (a.leftJob g (encodedRoot a.m w)).valid = true := by
  have hg : (a.leftJob g (encodedRoot a.m w)).g=a.m.group false g (encodedRoot a.m w) := by
    unfold Environment.leftJob
    dsimp only
    split <;> rfl
  unfold NativeGroupedTests.Job.valid
  simp [hg,genuine_group_support]

private theorem query_cast {n k : Nat} (h : n=k) (item : NativeTestProjection.Item n)
    (bits : Fin k → Bool) (p d : Nat) :
    let a := NativeTestProjection.Query.mk k bits (h ▸ item)
    let b := NativeTestProjection.Query.mk n (fun j=>bits (Fin.cast h j)) item
    MainDifferences.diff a.job.selected (fun T=>trackJet p d (monomialCount a.job.terms T : Int)) =
    MainDifferences.diff b.job.selected (fun T=>trackJet p d (monomialCount b.job.terms T : Int)) := by
  cases h
  rfl

def leftJobWord (s : GroupInput) {x : Wires s.1.a s.1.d → Bool} (p d Y : Nat)
    (h : 0 < (leftSourceBucket s).rowsBlock.set.card)
    (fits : ∀ i,(leftItem s x h i).terms.length ≤ Y)
    (i : Fin ((NonemptyGroup.mk (leftSourceBucket s) h).more+1)) :
    Fin (((NonemptyGroup.mk (leftSourceBucket s) h).item i).payload.group.length) → Bool :=
  fun j => (leftData s x p d Y h fits).word (Fin.cast (by
    change ((groupOrdered (leftSourceBucket s)).map (fun e=>(e.1,e.2.val))).length=_
    rw [List.length_map]
    exact leftOriginalCount s x) j)

theorem real_left_job_row (s : GroupInput) (x : Wires s.1.a s.1.d → Bool) (p d Y : Nat)
    (h : 0 < (leftSourceBucket s).rowsBlock.set.card)
    (fits : ∀ i,(leftItem s x h i).terms.length ≤ Y)
    (i : Fin ((NonemptyGroup.mk (leftSourceBucket s) h).more+1)) :
    let m := (NonemptyGroup.mk (leftSourceBucket s) h).item i
    let w := leftJobWord s p d Y h fits i
    (leftData s x p d Y h fits).script.exactJob.valueAt i =
      MainDifferences.diff ((leftSourceSelected m w).map (scopeIncidence m.b.q m.i))
        (fun T=>trackJet p d (monomialCount (liftRow m.b.q m.i) T : Int)) := by
  dsimp only
  rw [←actual_left_loaded_row_factor ((NonemptyGroup.mk (leftSourceBucket s) h).item i)
    (leftJobWord s p d Y h fits i) p d]
  unfold IsolatedProduct.Job.valueAt
  change MainDifferences.diff (((leftData s x p d Y h fits).script.query i).job.selected) _ = _
  exact query_cast _ _ _ p d

theorem real_left_empty_value (s : GroupInput) (x : Wires s.1.a s.1.d → Bool) (p d Y : Nat)
    (valid : (leftDataEmpty s x p d Y).valid=true) :
    leftValue (leftDataEmpty s x p d Y)=1 := by
  rw [leftValue,if_pos valid,IsolatedProduct.Job.value]
  change (∏ i : Fin 1, (leftDataEmpty s x p d Y).script.exactJob.valueAt i)=_
  rw [Fin.prod_univ_one]
  exact NativeEmptyGroup.dummy_jet _ _ _ _

private theorem group_get_nodup (a : NativeBucket.Job) : (groupOrdered a).Nodup := by
  unfold groupOrdered
  have bucket_var (h : Fin a.J) (e : Nat × Fin a.q.n)
      (he : e ∈ ({a with h:=h.val} : NativeBucket.Job).ordered) :
      NativeBalancedBlock.owner a.varsBlock e.2=h := by
    let b : NativeBucket.Job := {a with h:=h.val}
    obtain ⟨i,_,hi⟩ := (NativeBucket.listFrom_edges_iff b.cells 0 e).mp he
    let r : Fin a.q.rows.length := Fin.cast (NativeBucket.cells_length b) i
    have cell : e.2 ∈ b.cells.get (Fin.cast (NativeBucket.cells_length b).symm r) := by
      simpa [r] using hi
    have hv := ((NativeBucket.cell_membership b r e.2).mp cell).2.1
    apply Fin.ext
    apply (NativeBalancedBlock.block_owner b.varsBlock e.2).mp hv
  let f : Fin a.J → List (Nat × Fin a.q.n) :=
    fun h=>({a with h:=h.val} : NativeBucket.Job).ordered
  have H (l : List (Fin a.J)) (hl : l.Nodup) : (l.flatMap f).Nodup := by
    induction l with
    | nil => simp
    | cons h l ih =>
      rw [List.flatMap_cons,List.nodup_append]
      refine ⟨NativeBucket.listFrom_nodup _ _,ih hl.of_cons,?_⟩
      intro e he f hf ef
      subst f
      obtain ⟨k,hk,hm⟩ := List.mem_flatMap.mp hf
      have h_eq := (bucket_var h e he).symm.trans (bucket_var k e hm)
      subst k
      exact (List.nodup_cons.mp hl).1 hk
  exact H _ (List.nodup_finRange _)

private theorem loaded_raw_bit {α : Type} (xs : List α) (ys : List Bool)
    (len : xs.length=ys.length) (nd : xs.Nodup) (j : Fin xs.length) :
    (xs.get j,true) ∈ xs.zip ys ↔ ys.get (Fin.cast len j)=true := by
  have hl : (xs.zip ys).length=xs.length := by simp [List.length_zip,←len]
  have get_ (i : Fin (xs.zip ys).length) :
      (xs.zip ys).get i = (xs.get (Fin.cast hl i),ys.get (Fin.cast len (Fin.cast hl i))) := by
    simp only [List.get_eq_getElem,List.getElem_zip,Fin.coe_cast]
  rw [List.mem_iff_get]
  constructor
  · rintro ⟨i,hi⟩
    rw [get_] at hi
    have hxy := congrArg Prod.fst hi
    have e : Fin.cast hl i = j := by
      apply Fin.ext
      apply List.getElem?_inj (Fin.cast hl i).isLt nd
      rw [List.getElem?_eq_getElem (Fin.cast hl i).isLt,List.getElem?_eq_getElem j.isLt]
      exact congrArg some hxy
    simpa only [e] using congrArg Prod.snd hi
  · intro h
    refine ⟨Fin.cast hl.symm j,?_⟩
    rw [get_,show Fin.cast hl (Fin.cast hl.symm j)=j from Fin.ext rfl,h]

def pickedIdx (m : Member) (j : (keepScope (row m.b.q m.i)).small) :
    Fin m.payload.group.length :=
  (NativePhysicalSlots.slots m.payload.flags).get
    (Fin.cast (picked_size m.payload (group_order_certificate m.b m.i m.inside)) j)

private theorem picked_raw_pair (m : Member) (j : (keepScope (row m.b.q m.i)).small) :
    (groupOrdered m.b).get (Fin.cast (by simp [Member.payload,groupPayload]) (pickedIdx m j)) =
      (m.i.val,(keepScope (row m.b.q m.i)).embed j) := by
  let l := NativePhysicalSlots.slots m.payload.flags
  let k := Fin.cast (picked_size m.payload (group_order_certificate m.b m.i m.inside)) j
  have hf : m.payload.flags (l.get k)=true :=
    (NativePhysicalSlots.member _ _).mp (List.get_mem l k)
  have hp := congrArg (fun xs : List Nat=>xs[j.val]?)
    (group_order_certificate m.b m.i m.inside)
  have hL : j.val < l.length := k.isLt
  have hR : j.val < (keepScope (row m.b.q m.i)).slots.length := j.isLt
  have hv : (m.payload.group.get (pickedIdx m j)).2 =
      ((keepScope (row m.b.q m.i)).embed j).val := by
    change ((l.map (fun t => (m.payload.group.get t).2))[j.val]?) =
      (((keepScope (row m.b.q m.i)).slots.map Fin.val)[j.val]?) at hp
    have hLm : j.val < (l.map (fun t => (m.payload.group.get t).2)).length := by
      rwa [List.length_map]
    have hRm : j.val < ((keepScope (row m.b.q m.i)).slots.map Fin.val).length := by
      rwa [List.length_map]
    rw [List.getElem?_eq_getElem hLm,List.getElem?_eq_getElem hRm] at hp
    have q := Option.some.inj hp
    simp only [List.getElem_map] at q
    exact q
  apply Prod.ext
  · have hrow : (m.payload.group.get (pickedIdx m j)).1=m.i.val := of_decide_eq_true hf
    simpa only [Member.payload,groupPayload,List.get_eq_getElem,List.getElem_map] using hrow
  · apply Fin.ext
    simpa only [Member.payload,groupPayload,List.get_eq_getElem,List.getElem_map] using hv


private theorem left_block_row (a : Environment) (g : Fin a.m.a.J)
    (i : Fin a.m.a.q.rows.length) :
    i ∈ (leftSourceBucket (a.inp g)).rowsBlock.set ↔ Menu.leftOwner a.m.a i=g := by
  let b := leftSourceBucket (a.inp g)
  have h := NativeBalancedBlock.block_owner b.rowsBlock i
  change i ∈ b.rowsBlock.set ↔ (Menu.leftOwner a.m.a i).val=g.val at h
  exact h.trans (Fin.ext_iff ..).symm

private theorem leftGroupJob (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J)
    (h : 0 < (leftSourceBucket (a.inp g)).rowsBlock.set.card) :
    a.leftJob g (encodedRoot a.m w) =
      leftData (a.inp g) (encodedRoot a.m w) a.p a.d a.m.a.q.input.length h
        (measured_terms_fit (a.inp g) (encodedRoot a.m w) h) := by
  unfold Environment.leftJob
  dsimp only
  rw [dif_pos h]

theorem real_left_job_selected (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J)
    (h : 0 < (leftSourceBucket (a.inp g)).rowsBlock.set.card)
    (i : Fin ((NonemptyGroup.mk (leftSourceBucket (a.inp g)) h).more+1)) :
    let m := (NonemptyGroup.mk (leftSourceBucket (a.inp g)) h).item i
    let x := encodedRoot a.m w
    let Y := a.m.a.q.input.length
    let bits := leftJobWord (a.inp g) (x:=x) a.p a.d Y h (measured_terms_fit (a.inp g) x h) i
    (leftSourceSelected m bits).map (scopeIncidence m.b.q m.i) =
      blockSupport owner (toSourceSupport a.m w) m.i := by
  dsimp only
  apply selected_row_exact
  intro j
  rw [actual_row_selected_bit]
  change leftJobWord (a.inp g) a.p a.d a.m.a.q.input.length h
      (measured_terms_fit (a.inp g) (encodedRoot a.m w) h) i
      (pickedIdx ((NonemptyGroup.mk (leftSourceBucket (a.inp g)) h).item i) j)=true ↔ _
  let s := a.inp g
  let x := encodedRoot a.m w
  let A := leftData s x a.p a.d a.m.a.q.input.length h (measured_terms_fit s x h)
  let b := NonemptyGroup.mk (leftSourceBucket s) h
  let m := b.item i
  let e := scopeIncidence m.b.q m.i j
  let xs := groupOrdered m.b
  have wid : m.payload.group.length=xs.length := by
    change ((groupOrdered m.b).map (fun e=>(e.1,e.2.val))).length=(groupOrdered m.b).length
    exact List.length_map _
  let k : Fin xs.length := Fin.cast wid (pickedIdx m j)
  have key : xs.get k = (e.val.1.val,e.val.2) := picked_raw_pair m j
  have EqJob : a.leftJob g x = A := leftGroupJob a w g h
  have len : xs.length=A.mask.length :=
    (leftOriginalCount s x).trans (NativeGroupedTests.mask_width A).symm
  have mode : (xs.get k,true) ∈ xs.zip A.mask ↔ e ∈ toSourceSupport a.m w := by
    have hh := actual_left_source_membership a w g e
    rw [EqJob] at hh
    rw [key]
    exact hh.trans (and_iff_left ((left_block_row a g m.i).mp m.inside))
  exact (loaded_raw_bit xs A.mask len (group_get_nodup m.b) k).symm.trans mode

def leftRowEmbed (b : NonemptyGroup) : Fin (b.more+1) ↪ Fin b.b.q.rows.length where
  toFun i := (b.item i).i
  inj' := fun i j h => by
    have hp := congrArg Fin.val h
    change b.b.rowsBlock.lo+i.val=b.b.rowsBlock.lo+j.val at hp
    exact Fin.ext (Nat.add_left_cancel hp)

theorem real_left_row_set (b : NonemptyGroup) :
    (Finset.univ : Finset (Fin (b.more+1))).map (leftRowEmbed b) = b.b.rowsBlock.set := by
  classical
  ext i
  constructor
  · intro h
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
    exact (b.item j).inside
  · intro h
    have hi : b.b.rowsBlock.lo ≤ i.val ∧ i.val < b.b.rowsBlock.hi := by
      simpa only [NativeBalancedBlock.Block.set,Finset.mem_filter,Finset.mem_univ,true_and] using h
    let j : Fin (b.more+1) := ⟨i.val-b.b.rowsBlock.lo,by
      rw [b.more_eq,NativeBalancedBlock.block_size]
      omega⟩
    refine Finset.mem_map.mpr ⟨j,Finset.mem_univ _,?_⟩
    apply Fin.ext
    change b.b.rowsBlock.lo+(i.val-b.b.rowsBlock.lo)=i.val
    omega

/-- The actual left callback on a legal choice is the product of all
signed original source row factors in this group; the empty group has
the multiplicative identity. No factor equality is taken as input. -/
theorem actual_left_source_value (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    leftValue (a.leftJob g (encodedRoot a.m w)) =
      ∏ i ∈ blockSupport (Menu.leftOwner a.m.a) Finset.univ g,
        MainDifferences.diff (blockSupport owner (toSourceSupport a.m w) i)
          (fun T=>trackJet (a.leftJob g (encodedRoot a.m w)).p
            (a.leftJob g (encodedRoot a.m w)).d (monomialCount (liftRow a.m.a.q i) T : Int)) := by
  classical
  let s := a.inp g
  let x := encodedRoot a.m w
  rw [show blockSupport (Menu.leftOwner a.m.a) Finset.univ g =
      (leftSourceBucket s).rowsBlock.set from by
        ext i
        simp only [mem_blockSupport,Finset.mem_univ,true_and]
        exact (left_block_row a g i).symm]
  have hv := left_valid_encoded a w g
  by_cases h : 0 < (leftSourceBucket s).rowsBlock.set.card
  · let b := NonemptyGroup.mk (leftSourceBucket s) h
    let A := leftData s x a.p a.d a.m.a.q.input.length h (measured_terms_fit s x h)
    have e : a.leftJob g x = A := leftGroupJob a w g h
    change (a.leftJob g x).valid=true at hv
    rw [e] at hv
    rw [show a.leftJob g (encodedRoot a.m w)=A from e, leftValue,if_pos hv,
      IsolatedProduct.Job.value,← real_left_row_set b,Finset.prod_map]
    apply Finset.prod_congr rfl
    intro i _
    rw [real_left_job_row,real_left_job_selected]
    rfl
  · have e : a.leftJob g x = leftDataEmpty s x a.p a.d a.m.a.q.input.length := by
      change (if q : 0 < (leftSourceBucket s).rowsBlock.set.card then
        leftData s x a.p a.d a.m.a.q.input.length q (measured_terms_fit s x q)
        else leftDataEmpty s x a.p a.d a.m.a.q.input.length) = _
      rw [dif_neg h]
    change (a.leftJob g x).valid=true at hv
    rw [e] at hv
    rw [show a.leftJob g (encodedRoot a.m w)=_ from e, real_left_empty_value _ _ _ _ _ hv,
      Finset.card_eq_zero.mp (Nat.eq_zero_of_not_pos h),Finset.prod_empty]

#print axioms real_left_job_selected
#print axioms real_left_row_set
#print axioms actual_left_source_value


private theorem retype_row_product
    {I A : Type} [DecidableEq A] (is : Finset I) (S : I → Finset A)
    (v : I → Finset A → Int) {p d P D : Nat}
    (hp : p=P) (hd : d=D) (he : d+1=D+1) :
    retypeJet hp he (∏ i ∈ is, MainDifferences.diff (S i) (fun T=>trackJet p d (v i T))) =
      ∏ i ∈ is, MainDifferences.diff (S i) (fun T=>trackJet P D (v i T)) := by
  cases hp
  cases hd
  rfl

theorem actual_left_source_value_fixed (a : Environment) (w : Choices a.m) (g : Fin a.m.a.J) :
    retypeJet (left_dims a g (encodedRoot a.m w)).1
      (left_dims a g (encodedRoot a.m w)).2 (leftValue (a.leftJob g (encodedRoot a.m w))) =
      ∏ i ∈ blockSupport (Menu.leftOwner a.m.a) Finset.univ g,
        MainDifferences.diff (blockSupport owner (toSourceSupport a.m w) i)
          (fun T=>trackJet a.p a.d (monomialCount (liftRow a.m.a.q i) T : Int)) := by
  classical
  rw [actual_left_source_value]
  exact retype_row_product _ _ _
    (left_dims a g (encodedRoot a.m w)).1
    (Nat.add_right_cancel (left_dims a g (encodedRoot a.m w)).2)
    (left_dims a g (encodedRoot a.m w)).2

#print axioms actual_left_source_value_fixed


#print axioms left_valid_encoded
#print axioms real_left_job_row
#print axioms real_left_empty_value
end SharpETH.Compact.NativeBucket.Width.NativeModeMetadata
