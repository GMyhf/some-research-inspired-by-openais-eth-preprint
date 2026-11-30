import Paper7.MainSparseCharge

/-! Certificates for every actual path and path prefix. All costs are the
widths of new live clauses of its computed children. Historical clauses
remain counted even when a later branch removes them. -/

namespace Paper7.MainSparse
open scoped BigOperators

variable {V:Type} [DecidableEq V]

def clean (F:Form V) := ∀C∈F,¬taut C
def widthAtMost (F:Form V) (k:ℕ) := ∀C∈F,C.card≤k

theorem clean_child {F:Form V} (ok:clean F) {M:ℕ} (m:0<M) {p:Candidate V}
    (opt:Optimal F M p) (s:Bool) : clean (child F p s) := by
  intro C hC
  have incl {D E:Cl V} (le:D⊆E) (ne:¬taut E) : ¬taut D := fun ⟨l,h,opp⟩ => ne ⟨l,le h,le opp⟩
  have member := (Finset.mem_filter.mp hC).1
  rcases Finset.mem_union.mp member with old|added
  · exact ok _ (Finset.mem_sdiff.mp old).1
  · cases s with
    | false =>
      obtain ⟨Y,sel⟩ := selected_witness m opt.valid
      have eq : C=p.2 := by simpa [additions] using added
      exact eq ▸ incl (Finset.mem_filter.mp sel).2.2 (ok _ (Finset.mem_filter.mp sel).1)
    | true =>
      rcases Finset.mem_union.mp added with pe|unit
      · obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp pe
        exact incl Finset.sdiff_subset (ok _ (Finset.mem_filter.mp hY).1)
      · obtain ⟨⟨v,b⟩,_,rfl⟩ := Finset.mem_image.mp unit
        cases b <;> simp [taut,flip]

theorem width_child {F:Form V} {k:ℕ} (ok:widthAtMost F k) {M:ℕ} (m:0<M) {p:Candidate V}
    (opt:Optimal F M p) (s:Bool) : widthAtMost (child F p s) k := by
  intro C hC
  by_cases old:C∈F
  · exact ok _ old
  · obtain ⟨Y,hY⟩ := selected_witness m opt.valid
    obtain ⟨mem,width,_⟩ := Finset.mem_filter.mp hY
    have narrow := (insertion_width opt.valid s (Finset.mem_sdiff.mpr ⟨hC,old⟩)).2
    have cap := ok Y mem
    omega

structure Event (V:Type) where
  side : Bool
  petalWidth : ℕ
  added : Form V

def record (F:Form V) (p:Candidate V) (s:Bool) : Event V :=
  ⟨s,p.1-p.2.card,inserted F p s⟩

inductive Walk (initial:Form V) (M:ℕ) : List (Event V)→ Form V→Form V→Prop
  | start : Walk initial M [] initial ∅
  | step {es F B p} (previous:Walk initial M es F B) (chosen:pick F M=some p) (s:Bool) :
    Walk initial M (record F p s::es) (child F p s) (marksAfter F B p s)

def total (j:ℕ) (es:List (Event V)) := (es.map (fun e => level e.added j)).sum
def heavy (j:ℕ) (es:List (Event V)) := es.countP (fun e => e.side && decide (e.petalWidth=j))

omit [DecidableEq V] in
@[simp] theorem total_cons (j:ℕ) (e:Event V) (es:List (Event V)) :
    total j (e::es) = level e.added j+total j es := rfl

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
    have opt := pick_optimal F (by omega) p found
    exact ⟨minimal_antichain _,clean_child safe (by omega) opt s,width_child cap (by omega) opt s,
      marks_subset _ _ _ _,marks_step sub m opt s bnd⟩

theorem Walk.account {initial:Form V} (first:antichain initial) (cl:clean initial) {k:ℕ} (width:widthAtMost initial k)
    {M:ℕ} (m:2≤M) {es F B} (walk:Walk initial M es F B) (j:ℕ) (narrow:j+1<k) :
    total (j+1) es≤level B (j+1)+∑i∈Finset.range j,2*M^(j-i)*total (i+1) es := by
  induction walk with
  | start => simp [total]
  | @step es F B p prev found s ih =>
    obtain ⟨anti,_,_,sub,old⟩ := prev.invariants first cl width m
    have opt := pick_optimal F (by omega) p found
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

end Paper7.MainSparse

#print axioms Paper7.MainSparse.Walk.invariants
#print axioms Paper7.MainSparse.Walk.insertions
