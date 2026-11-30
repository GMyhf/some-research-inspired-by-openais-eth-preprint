import Paper7.DegreeThreePlaneAddressRanks

/-! Before chronological phase t, the current signal or rail is its
initial slot or the result of its last actual update. This finite maximum
has a recursion at every original occurrence and an indicator-sum formula. -/
noncomputable section
namespace Paper7.DegreeThreeHamiltonian.PlaneCross.Address
open scoped Classical BigOperators
open Finset
variable {p:Input}
def active (p:Input) (t:ℕ) (f:A p→Prop):Finset (A p):=univ.filter (fun h=>(rank p h).val<t ∧ f h)
@[simp] theorem mem_active (t:ℕ) (f:A p→Prop) (i:A p):i∈active p t f ↔ (rank p i).val<t ∧ f i:=by simp [active]
def last (p:Input) (S:Finset (A p)) (h:S.Nonempty):A p:=Classical.choose (S.exists_max_image (key p) h)
theorem last_spec (S:Finset (A p)) (h:S.Nonempty):last p S h∈S ∧ ∀i∈S,key p i≤key p (last p S h):=
  Classical.choose_spec (S.exists_max_image (key p) h)
theorem last_unique (S:Finset (A p)) (h:S.Nonempty) {j:A p} (mem:j∈S) (max_:∀i∈S,key p i≤key p j):
    last p S h=j:=key_inj p (le_antisymm (max_ _ (last_spec S h).1) ((last_spec S h).2 j mem))
def latest (p:Input) (S:Finset (A p)) (init:ℕ) (f:A p→ℕ):ℕ:=if h:S.Nonempty then f (last p S h) else init
theorem latest_sum (S:Finset (A p)) (init:ℕ) (f:A p→ℕ):latest p S init f=
    (if S=∅ then init else 0)+∑i:A p,if i∈S ∧ ∀j∈S,key p j≤key p i then f i else 0:=by
  classical
  by_cases H:S.Nonempty
  · let t:=last p S H
    have iff_ (i:A p):(i∈S ∧ ∀j∈S,key p j≤key p i) ↔ i=t:=by
      constructor
      · intro h;exact (last_unique S H h.1 h.2).symm
      · rintro rfl;exact last_spec S H
    simp only [latest,dif_pos H,if_neg H.ne_empty,Nat.zero_add,iff_]
    simp [t]
  · have nil:=Finset.not_nonempty_iff_eq_empty.mp H
    subst S;simp [latest]
theorem active_zero (f:A p→Prop):active p 0 f=∅:=by ext i;simp
theorem active_succ (t:A p) (f:A p→Prop):active p (t.val+1) f=
    if f (order p t) then insert (order p t) (active p t.val f) else active p t.val f:=by
  classical
  ext i
  by_cases eq:i=order p t
  · subst i;by_cases h:f (order p t) <;>simp [h]
  · have ne:rank p i≠t:=fun e=>eq ((order_rank p i).symm.trans (congrArg (order p) e))
    have change_:(rank p i).val<t.val+1 ↔ (rank p i).val<t.val:=by
      have h:(rank p i).val≠t.val:=fun e=>ne (Fin.ext e)
      omega
    by_cases h:f (order p t) <;>simp [h,eq,change_]
theorem latest_succ (t:A p) (f:A p→Prop) (fresh:ℕ) (write:A p→ℕ):
    latest p (active p (t.val+1) f) fresh write=
      if f (order p t) then write (order p t) else latest p (active p t.val f) fresh write:=by
  classical
  rw [active_succ];by_cases goes:f (order p t)
  · simp only [if_pos goes,latest,Finset.insert_nonempty,dif_pos]
    apply congrArg write
    apply last_unique _ _ (Finset.mem_insert_self _ _)
    intro i inside
    rcases Finset.mem_insert.mp inside with eq|old
    · rw [eq]
    · have cmp:rank p i<rank p (order p t):=by rw [rank_order];exact (mem_active ..).mp old |>.1
      exact ((rank_cmp p _ _).mp cmp).le
  · simp only [if_neg goes]

def cuts (p:Input) (i j:A p):Prop:=(key p j < key p i) ∧ (j.val < i.val)
def cross (p:Input) (i:A p):Finset (A p):=univ.filter (cuts p i)
def C (p:Input) (i:A p):ℕ:=(cross p i).card
def offset (p:Input) (i j:A p):ℕ:=((cross p i).filter (fun h=>h<j)).card
def baseN (p:Input):ℕ:=2*p.n+12*p.m+3
def firstM (p:Input):ℕ:=baseN p+(p.n+6*p.m)
def sizeAt (p:Input) (t:ℕ):ℕ:=firstM p+∑i∈active p t (fun _=>True), (14+72*C p i)
def ownerSlot (p:Input) (t:ℕ) (v:Fin p.n):ℕ:=
  latest p (active p t (fun h=>Compiler.owner p h=v)) (baseN p+v.val)
    (fun h=>sizeAt p (rank p h).val+16*C p h+1)
def rail (p:Input) (t:ℕ) (j:A p) (r:Fin 4):ℕ:=
  latest p (active p t (fun h=>cuts p h j))
    (sizeAt p (rank p j).val+72*C p j+(rung r).val)
    (fun h=>sizeAt p (rank p h).val+4*(4*offset p h j+r.val)+(if r.val%2=1 then 3 else 0))
theorem initial_size:sizeAt p 0=firstM p:=by simp [sizeAt,active_zero]
theorem initial_owner (v:Fin p.n):ownerSlot p 0 v=baseN p+v.val:=by simp [ownerSlot,active_zero,latest]
theorem size_succ (t:A p):sizeAt p (t.val+1)=sizeAt p t.val+(14+72*C p (order p t)):=by
  have absent:order p t∉active p t.val (fun _=>True):=by simp
  simp only [sizeAt,active_succ,if_true,Finset.sum_insert absent]
  omega
theorem owner_succ (t:A p) (v:Fin p.n):ownerSlot p (t.val+1) v=
    if Compiler.owner p (order p t)=v then sizeAt p t.val+16*C p (order p t)+1 else ownerSlot p t.val v:=by
  unfold ownerSlot;rw [latest_succ];simp only [rank_order]
theorem rail_succ (t:A p) (j:A p) (r:Fin 4):rail p (t.val+1) j r=
    if cuts p (order p t) j then sizeAt p t.val+4*(4*offset p (order p t) j+r.val)+(if r.val%2=1 then 3 else 0)
    else rail p t.val j r:=by
  unfold rail;rw [latest_succ];simp only [rank_order]
theorem fresh_rail (t:A p) (r:Fin 4):rail p (t.val+1) (order p t) r=sizeAt p t.val+72*C p (order p t)+(rung r).val:=by
  have none:active p (t.val+1) (fun h=>cuts p h (order p t))=∅:=by
    ext j;simp only [mem_active,Finset.notMem_empty,iff_false,not_and]
    intro a h
    have later:rank p (order p t)<rank p j:=rank_lt h.1
    rw [rank_order] at later
    exact (Nat.not_lt_of_ge (Nat.succ_le_of_lt later)) a
  simp [rail,none,latest]
end Paper7.DegreeThreeHamiltonian.PlaneCross.Address
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.rail_succ
#print axioms Paper7.DegreeThreeHamiltonian.PlaneCross.Address.fresh_rail

