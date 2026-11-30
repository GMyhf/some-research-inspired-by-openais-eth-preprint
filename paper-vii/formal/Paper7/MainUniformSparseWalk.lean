import Paper7.MainSparseParameter

/-! The path insertion bounds hold for every width-first, largest-heart
choice. This lets the physical enumerator break remaining ties by their
numeric input-file rank. -/
namespace Paper7.MainUniform.SparseOrder
open MainSparse
open scoped BigOperators
variable {V:Type} [DecidableEq V]

inductive Walk (initial:Form V) (M:ℕ) : List (Event V)→ Form V→Form V→Prop
  | start : Walk initial M [] initial ∅
  | step {es F B p} (previous:Walk initial M es F B) (chosen:Optimal F M p) (s:Bool) :
    Walk initial M (record F p s::es) (child F p s) (marksAfter F B p s)

theorem Walk.invariants {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) :
    antichain F ∧ clean F ∧ widthAtMost F k ∧ B⊆F ∧ boundedMarks B M k := by
  induction walk with
  | start =>
    refine ⟨first,cl,width,Finset.empty_subset _,?_⟩
    intro j _ S _ _
    simp [degree,selected,Nat.zero_lt_of_lt (show 1<M by omega)]
  | @step es F B p prev found s ih =>
    obtain ⟨_,safe,cap,sub,bnd⟩ := ih
    have opt := found
    exact ⟨minimal_antichain _,clean_child safe (by omega) opt s,width_child cap (by omega) opt s,
      marks_subset _ _ _ _,marks_step sub m opt s bnd⟩

theorem Walk.account {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) (j:ℕ) (narrow:j+1<k) :
    total (j+1) es≤level B (j+1)+∑i∈Finset.range j,2*M^(j-i)*total (i+1) es := by
  induction walk with
  | start => simp [total]
  | @step es F B p prev found s ih =>
    obtain ⟨anti,_,_,sub,old⟩ := prev.invariants first cl width m
    have opt := found
    have budget := loss_bound anti sub old opt s j narrow
    have acct := mark_balance sub p s (j+1)
    simp only [total_cons,record,Nat.mul_add,Finset.sum_add_distrib]
    omega

private theorem geometric_three (j:ℕ) : 1+2*∑i∈Finset.range j,3^i=3^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ,pow_succ]
    omega

private theorem envelope (M n j:ℕ) :
    4*n*M^j+(∑i∈Finset.range j,2*M^(j-i)*(4*(3*M)^i*n))=4*(3*M)^j*n := by
  have term (i:ℕ) (hi:i∈Finset.range j) :
      2*M^(j-i)*(4*(3*M)^i*n)=(8*n*M^j)*3^i := by
    have powers : M^(j-i)*M^i=M^j := by rw [←pow_add,Nat.sub_add_cancel (Nat.le_of_lt (Finset.mem_range.mp hi))]
    rw [mul_pow,←powers]
    ring
  rw [Finset.sum_congr rfl term,←Finset.mul_sum,mul_pow,←geometric_three j]
  ring

theorem Walk.insertions [Fintype V] {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) (j:ℕ) (narrow:j+1<k) :
    total (j+1) es≤4*(3*M)^j*Fintype.card V := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have left := live_bound (walk.invariants first cl width m).2.2.2.2 j narrow
    apply (walk.account first cl width m j narrow).trans
    apply (Nat.add_le_add left (Finset.sum_le_sum (fun i hi => Nat.mul_le_mul_left _
      (ih i (Finset.mem_range.mp hi) (by have lt := Finset.mem_range.mp hi; omega))))).trans_eq
    exact envelope M (Fintype.card V) j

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
    have opt := chosen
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
    have opt := chosen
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
    have opt := chosen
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

end Paper7.MainUniform.SparseOrder
#print axioms Paper7.MainUniform.SparseOrder.Walk.depth_bound
#print axioms Paper7.MainUniform.SparseOrder.Walk.rare_bound
