import Paper7.DegreeThreePlaneAddressLast

/-! The chronological prefix is the reverse of the labels stored in the
growing graph. Its target-sorted crossing indices are exactly the
increasing original addresses tested by the bare input printer. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical
open Finset
variable {p:Input}
def crossings (p:Input) (i:A p):List (A p):=(List.finRange (Compiler.count p)).filter (fun j=>decide (cuts p i j))
@[simp] theorem mem_crossings (i j:A p):j∈crossings p i ↔ cuts p i j:=by simp [crossings,List.mem_finRange]
theorem crossing_order (i:A p):(crossings p i).Pairwise (·<·):=(List.pairwise_lt_finRange _).filter _
theorem crossing_set (i:A p):(crossings p i).toFinset=cross p i:=by ext a;simp [cross]
theorem crossing_count (i:A p):(crossings p i).length=C p i:=by
  rw [C,←crossing_set, List.toFinset_card_of_nodup (crossing_order i).nodup]
theorem crossing_offset (i:A p) (t:Fin (crossings p i).length):offset p i (crossings p i)[t.val]=t.val:=by
  let xs:=crossings p i
  have strict_:=List.pairwise_iff_getElem.mp (crossing_order i)
  have lower:((cross p i).filter (fun h=>h<xs[t.val]))=(xs.take t.val).toFinset:=by
    ext a
    simp only [Finset.mem_filter,←crossing_set,List.mem_toFinset,List.mem_iff_getElem]
    constructor
    · rintro ⟨⟨j,hj,rfl⟩,lt⟩
      have before:j<t.val:=by
        by_contra! e
        rcases eq_or_lt_of_le e with eq|later
        · subst j;exact (lt_irrefl _) lt
        · exact (asymm lt (strict_ _ _ t.isLt hj later))
      refine ⟨j,by rw [List.length_take];exact Nat.lt_min.mpr ⟨before,hj⟩,?_⟩
      simp [xs]
    · rintro ⟨j,hj,rfl⟩
      have before:j<t.val:=(Nat.lt_min.mp (by simpa only [List.length_take] using hj)).1
      have in_:j<xs.length:=before.trans t.isLt
      simp only [List.getElem_take]
      exact ⟨⟨j,in_,rfl⟩,strict_ _ _ in_ t.isLt before⟩
  change ((cross p i).filter (fun h=>h<xs[t.val])).card=_
  rw [lower,List.toFinset_card_of_nodup ((crossing_order i).nodup.take)]
  simp

def old (p:Input) (t:ℕ):List (A p):=((ordered p).take t).reverse
def labels (p:Input) (t:ℕ):List (Occurrence.Label p.n p.m):=(old p t).map (Occurrence.item p.T)
@[simp] theorem old_len (t:ℕ) (bound:t≤Compiler.count p):(old p t).length=t:=by simp [old,ordered,Nat.min_eq_left bound]
@[simp] theorem labels_nil (p:Input):labels p 0=[]:=by simp [labels,old]
theorem old_succ (t:A p):old p (t.val+1)=order p t::old p t.val:=by
  have h:t.val<(ordered p).length:=by simp [ordered]
  unfold old;rw [List.take_succ_eq_append_getElem h,List.reverse_append]
  simp [ordered]
theorem labels_succ (t:A p):labels p (t.val+1)=Occurrence.item p.T (order p t)::labels p t.val:=by
  simp [labels,old_succ]
theorem labels_end (p:Input):labels p (Compiler.count p)=Occurrence.route p.T:=by
  have len:(ordered p).length=Compiler.count p:=List.length_ofFn
  unfold labels old
  rw [←len,List.take_length,List.map_reverse,←route_eq,List.reverse_reverse]
theorem mem_old (t:ℕ) (i:A p):i∈old p t ↔ (rank p i).val<t:=by
  rw [old,List.mem_reverse,List.mem_iff_getElem]
  simp only [List.length_take,ordered,List.length_ofFn,List.getElem_take,List.getElem_ofFn]
  constructor
  · rintro ⟨j,lt,eq⟩;rw [←eq,rank_order];exact (Nat.lt_min.mp lt).1
  · intro lt;exact ⟨(rank p i).val,Nat.lt_min.mpr ⟨lt,(rank p i).isLt⟩,order_rank ..⟩
def idAt (p:Input) (t:ℕ) (j:Fin (labels p t).length):A p:=
  (old p t)[j.val]'(by simpa only [labels,List.length_map] using j.isLt)
theorem id_mem (t:ℕ) (j:Fin (labels p t).length):idAt p t j∈old p t:=List.getElem_mem ..
theorem id_inj (p:Input) (t:ℕ):Function.Injective (idAt p t):=by
  have ordered_: (ordered p).Nodup:=List.nodup_ofFn.mpr (order p).injective
  have no:(old p t).Nodup:=by rw [old,List.nodup_reverse];exact ordered_.take
  intro a b eq
  apply Fin.ext
  let a':Fin (old p t).length:=⟨a.val,by simpa [labels] using a.isLt⟩
  let b':Fin (old p t).length:=⟨b.val,by simpa [labels] using b.isLt⟩
  have inj:=List.nodup_iff_injective_getElem.mp no
  exact congrArg (Fin.val : Fin (old p t).length→ℕ) (@inj a' b' eq)
theorem label_at (t:ℕ) (j:Fin (labels p t).length):(labels p t)[j]=Occurrence.item p.T (idAt p t j):=by
  change ((old p t).map _)[j.val]=_
  exact List.getElem_map _
theorem target_lt (i j:A p):Occurrence.target (Occurrence.item p.T i) < Occurrence.target (Occurrence.item p.T j) ↔ j < i := by
  rw [Occurrence.item_target,Occurrence.item_target]
  have hi:=i.isLt;have hj:=j.isLt;change _ ↔ j.val < i.val
  unfold Compiler.count at hi hj;omega
def typedCrossings (p:Input) (t:A p):List (Fin (labels p t.val).length):=
  Schedule.crossings Occurrence.target (Occurrence.item p.T (order p t)) (labels p t.val)
theorem mapped_crossings (t:A p):(typedCrossings p t).map (idAt p t.val)=crossings p (order p t):=by
  have mo (j:Fin (labels p t.val).length):j∈typedCrossings p t ↔ idAt p t.val j<order p t:=by
    rw [typedCrossings,Schedule.occurs,label_at,target_lt]
  apply List.eq_of_perm_of_sorted (r:=fun a b:A p=>a≤b)
  · apply (List.perm_ext_iff_of_nodup ((Schedule.unique_ ..).map (id_inj p t.val)) (crossing_order _).nodup).mpr
    intro i
    rw [List.mem_map,mem_crossings]
    constructor
    · rintro ⟨j,mem,rfl⟩
      have h:rank p (idAt p t.val j)<rank p (order p t):=by rw [rank_order];exact (mem_old ..).mp (id_mem ..)
      exact ⟨(rank_cmp ..).mp h,(mo j).mp mem⟩
    · rintro ⟨h,lt⟩
      have rank_:rank p i<t:=by simpa only [rank_order] using rank_lt h
      obtain ⟨j,hj,eq⟩:=List.mem_iff_getElem.mp ((mem_old ..).mpr rank_)
      let b:Fin (labels p t.val).length:=⟨j,by simpa only [labels,List.length_map] using hj⟩
      have e:idAt p t.val b=i:=eq
      exact ⟨b,(mo b).mpr (e.symm ▸ lt),e⟩
  · apply List.pairwise_map.mpr
    apply (Schedule.descending ..).imp_of_mem
    intro a b _ _ cmp
    rw [label_at t.val b,label_at t.val a,Occurrence.item_target,Occurrence.item_target] at cmp
    have ha: (idAt p t.val a).val<p.m*3:=(idAt p t.val a).isLt
    have hb: (idAt p t.val b).val<p.m*3:=(idAt p t.val b).isLt
    change (idAt p t.val a).val≤(idAt p t.val b).val;omega
  · exact (crossing_order _).imp (fun e=>le_of_lt e)
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.mapped_crossings
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.crossing_offset

