import Paper7.MainSparsePaths

/-! Simultaneous path depth and rare-branch budgets for the actual
deterministic choices, with the printed constants. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

def depthConstant (k M:ℕ) := 4*∑i∈Finset.range (k-1),(3*M)^i
def rareConstant (k:ℕ) := 4*∑i∈Finset.range (k-1),3^i
def rare (es:List (Event V)) := es.countP Event.side

omit [DecidableEq V] in
theorem heavy_cons (j:ℕ) (e:Event V) (es:List (Event V)) :
    heavy j (e::es)=(if e.side=true ∧ e.petalWidth=j then 1 else 0)+heavy j es := by
  rcases e with ⟨s,w,z⟩
  cases s <;> by_cases eq:w=j <;> simp [heavy,eq,Nat.add_comm]

private theorem some_new {F:Form V} (anti:antichain F) (clean:clean F) {M:ℕ} (m:0<M)
    {p:Candidate V} (opt:Optimal F M p) (s:Bool) : (inserted F p s).Nonempty := by
  cases s with
  | false => exact ⟨_,left_insertion anti m opt.valid⟩
  | true =>
    obtain ⟨Y,h⟩ := selected_witness m opt.valid
    exact ⟨_,right_petal anti clean opt.valid h⟩

theorem Walk.depth_raw {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) :
    es.length≤∑i∈Finset.range (k-1),total (i+1) es := by
  induction walk with
  | start => simp
  | @step es F B p prev chosen s ih =>
    obtain ⟨anti,safe,cap,_,_⟩ := prev.invariants first cl width m
    have opt := pick_optimal F (by omega) p chosen
    obtain ⟨Y,hY⟩ := selected_witness (by omega) opt.valid
    have bounded := cap Y (Finset.mem_filter.mp hY).1
    obtain ⟨E,added⟩ := some_new anti safe (by omega) opt s
    obtain ⟨nz,sm⟩ := insertion_width opt.valid s added
    have ysize := (Finset.mem_filter.mp hY).2.1
    have place : E.card-1∈Finset.range (k-1) := Finset.mem_range.mpr (by omega)
    have one : 1≤level (inserted F p s) (E.card-1+1) :=
      Finset.card_pos.mpr ⟨E,Finset.mem_filter.mpr ⟨added,by omega⟩⟩
    have atLeast := one.trans (Finset.single_le_sum (f := fun i => level (inserted F p s) (i+1))
      (fun _ _ => Nat.zero_le _) place)
    change 1≤∑i∈Finset.range (k-1),level (inserted F p s) (i+1) at atLeast
    simp only [List.length_cons,total_cons,record,Finset.sum_add_distrib]
    omega

theorem Walk.heavy_raw {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) (j:ℕ) :
    M^j*heavy j es≤total j es := by
  induction walk with
  | start => simp [heavy,total]
  | @step es F B p prev chosen s ih =>
    obtain ⟨anti,safe,_,_,_⟩ := prev.invariants first cl width m
    have opt := pick_optimal F (by omega) p chosen
    rw [heavy_cons,total_cons,Nat.mul_add]
    change M^j*(if s=true ∧ p.1-p.2.card=j then 1 else 0)+_≤level (inserted F p s) j+_
    apply Nat.add_le_add _ ih
    split
    next hit =>
      rcases hit with ⟨rfl,rfl⟩
      simpa [level] using right_insertions anti safe opt.valid
    next => simp

theorem Walk.rare_eq {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) :
    rare es=∑i∈Finset.range (k-1),heavy (i+1) es := by
  induction walk with
  | start => simp [rare,heavy]
  | @step es F B p prev chosen s ih =>
    have cap := (prev.invariants first cl width m).2.2.1
    have opt := pick_optimal F (by omega) p chosen
    obtain ⟨Y,hY⟩ := selected_witness (by omega) opt.valid
    have lim := cap Y (Finset.mem_filter.mp hY).1
    have size := (Finset.mem_filter.mp hY).2.1
    have core := Finset.card_pos.mpr opt.valid.1
    have smaller := opt.valid.2.1
    let J := p.1-p.2.card
    have j0 : 0<J := Nat.sub_pos_of_lt smaller
    have room : J-1<k-1 := by dsimp [J]; omega
    have eq (i:ℕ) : (p.1-p.2.card=i+1) ↔ i=J-1 := by change (J=i+1) ↔ _; omega
    simp only [heavy_cons,record,Finset.sum_add_distrib,←ih]
    cases s <;> simp [rare,eq,room,Nat.add_comm]

theorem Walk.depth_bound [Fintype V] {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) :
    es.length≤depthConstant k M*Fintype.card V := by
  apply (walk.depth_raw first cl width m).trans
  apply (Finset.sum_le_sum (s := Finset.range (k-1)) (fun i hi =>
    walk.insertions first cl width m i (by have lt := Finset.mem_range.mp hi; omega))).trans_eq
  simp [depthConstant,Finset.mul_sum,Finset.sum_mul]

theorem Walk.rare_bound [Fintype V] {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) :
    M*rare es≤rareConstant k*Fintype.card V := by
  have each (i:ℕ) (hi:i∈Finset.range (k-1)) : M*heavy (i+1) es≤4*3^i*Fintype.card V := by
    have a := (walk.heavy_raw first cl width m (i+1)).trans
      (walk.insertions first cl width m i (by have h := Finset.mem_range.mp hi; omega))
    have pos : 0<M^i := pow_pos (by omega) _
    apply Nat.le_of_mul_le_mul_left _ pos
    convert a using 1 <;> ring
  rw [walk.rare_eq first cl width m,Finset.mul_sum]
  apply (Finset.sum_le_sum each).trans_eq
  simp [rareConstant,Finset.mul_sum,Finset.sum_mul]

end Paper7.MainSparse

#print axioms Paper7.MainSparse.Walk.depth_bound
#print axioms Paper7.MainSparse.Walk.rare_bound
