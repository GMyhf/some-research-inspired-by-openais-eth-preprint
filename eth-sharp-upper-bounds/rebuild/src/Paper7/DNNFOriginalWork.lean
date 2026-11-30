import Paper7.DNNFOriginalCNF

/-! Charged routing and materialization of every allowed-row set. Each
constraint is routed once per visited branching node. A failing constraint can
short-circuit the evaluation of a row; the count below charges each test that
was actually reached. -/
noncomputable section
namespace Paper7.DNNF.OrdinaryTree
open Finset
open scoped BigOperators Classical
variable {V : Type} [DecidableEq V]

namespace Tree

structure Partition (A : Type) where
  left : List A
  right : List A
  tests : ℕ

def partition (s : Finset V) : List (Constraint V) → Partition (Constraint V)
  | [] => ⟨[],[],0⟩
  | c::cs =>
    let rest := partition s cs
    if c.vars ⊆ s then ⟨c::rest.left,rest.right,rest.tests+1⟩
    else ⟨rest.left,c::rest.right,rest.tests+1⟩

theorem partition_spec (p : Tree V) (cs : List (Constraint V)) :
    (partition p.scope cs).left = leftPart p cs ∧
    (partition p.scope cs).right = rightPart p cs ∧
    (partition p.scope cs).tests = cs.length := by
  induction cs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons c cs ih =>
    by_cases h : c.vars ⊆ p.scope <;>
      simp [partition,h,ih.1,ih.2.1,ih.2.2,leftPart,rightPart]

def weight (price : Constraint V → ℕ) (cs : List (Constraint V)) := (cs.map price).sum

theorem partition_weight (s : Finset V) (cs : List (Constraint V)) (price : Constraint V → ℕ) :
    weight price (partition s cs).left + weight price (partition s cs).right = weight price cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.vars ⊆ s <;>
      simp only [partition,h,if_true,if_false,weight,List.map_cons,List.sum_cons] at * <;> omega

structure Check where
  accepts : Bool
  work : ℕ

def check (z : V → Bool) (price : Constraint V → ℕ) : List (Constraint V) → Check
  | [] => ⟨true,0⟩
  | c::cs =>
    if c.read z then
      let tail := check z price cs
      ⟨tail.accepts,price c + tail.work⟩
    else ⟨false,price c⟩

omit [DecidableEq V] in
theorem check_spec (z : V → Bool) (price : Constraint V → ℕ) (cs : List (Constraint V)) :
    (check z price cs).accepts = cs.all (fun c => c.read z) ∧
      (check z price cs).work ≤ weight price cs := by
  induction cs with
  | nil => exact ⟨rfl,le_rfl⟩
  | cons c cs ih =>
    cases h : c.read z
    · simp [check,h,weight]
    · exact ⟨by simp [check,h,ih.1],
        by simpa only [check,h,if_true,weight,List.map_cons,List.sum_cons] using
            Nat.add_le_add_left ih.2 (price c)⟩

structure Prepared (V : Type) where
  tree : Tree V
  routingTests : ℕ
  evaluationWork : ℕ
  bagRows : ℕ

def prepare (price : Constraint V → ℕ) : Tree V → List (Constraint V) → Prepared V
  | .single b, cs =>
    let run (a : b.vars → Bool) := check (rowExtension b.vars a) price cs
    let rows := univ.filter (fun a => (run a).accepts)
    ⟨.single ⟨b.vars,rows⟩,0,∑ a, (run a).work,Fintype.card (b.vars → Bool)⟩
  | .attach p q, cs =>
    let split := partition p.scope cs
    let l := prepare price p split.left
    let r := prepare price q split.right
    ⟨.attach l.tree r.tree,split.tests+l.routingTests+r.routingTests,
      l.evaluationWork+r.evaluationWork,l.bagRows+r.bagRows⟩

theorem prepare_tree (t : Tree V) (price : Constraint V → ℕ) (cs : List (Constraint V)) :
    (prepare price t cs).tree = t.place cs := by
  induction t generalizing cs with
  | single b =>
    change Tree.single ⟨b.vars,_⟩ = Tree.single ⟨b.vars,_⟩
    congr 2
    ext a
    simp [(check_spec _ price cs).1]
  | attach p q hp hq =>
    simp only [prepare,place,hp,hq,(partition_spec p cs).1,(partition_spec p cs).2.1]

theorem prepare_bound (t : Tree V) (cs : List (Constraint V)) (w : ℕ) (hw : t.bounded w)
    (price : Constraint V → ℕ) :
    (prepare price t cs).routingTests + cs.length ≤ t.size * cs.length ∧
    (prepare price t cs).evaluationWork ≤ 2^w * weight price cs ∧
    (prepare price t cs).bagRows ≤ t.size * 2^w := by
  induction t generalizing cs with
  | single b =>
    have count : Fintype.card (b.vars → Bool) = 2^b.vars.card := by simp
    have bound : 2^b.vars.card ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
    refine ⟨by simp [prepare,size],?_,by simpa [prepare,size,count] using bound⟩
    change (∑ a : b.vars → Bool, (check (rowExtension b.vars a) price cs).work) ≤ _
    calc
      _ ≤ ∑ _ : b.vars → Bool, weight price cs :=
        Finset.sum_le_sum (fun a _ => (check_spec _ price cs).2)
      _ = 2^b.vars.card * weight price cs := by
        simp [count]
      _ ≤ _ := Nat.mul_le_mul_right _ bound
  | attach p q hp hq =>
    let split := partition p.scope cs
    obtain ⟨pl,pe,pr⟩ := hp split.left hw.1
    obtain ⟨ql,qe,qr⟩ := hq split.right hw.2
    have lengths : split.left.length + split.right.length = cs.length := by
      simpa [weight,split] using partition_weight p.scope cs (fun _ => 1)
    have wsum := partition_weight p.scope cs price
    have pos (u : Tree V) : 1 ≤ u.size := by
      induction u with
      | single => exact le_rfl
      | attach a b ha _ => exact ha.trans (Nat.le_add_right _ _)
    constructor
    · change split.tests + (prepare price p split.left).routingTests +
          (prepare price q split.right).routingTests + cs.length ≤ (p.size+q.size)*cs.length
      have visits : split.tests = cs.length := (partition_spec p cs).2.2
      have extra₁ := Nat.mul_le_mul_right split.right.length (pos p)
      have extra₂ := Nat.mul_le_mul_right split.left.length (pos q)
      rw [visits,←lengths,Nat.add_mul,Nat.mul_add,Nat.mul_add]
      simp only [Nat.one_mul] at extra₁ extra₂
      omega
    · constructor
      · change (prepare price p split.left).evaluationWork +
            (prepare price q split.right).evaluationWork ≤ _
        calc
          _ ≤ 2^w * weight price split.left + 2^w * weight price split.right := Nat.add_le_add pe qe
          _ = _ := by rw [←Nat.mul_add,wsum]
      · change (prepare price p split.left).bagRows + (prepare price q split.right).bagRows ≤ (p.size+q.size)*2^w
        rw [Nat.add_mul]
        exact Nat.add_le_add pr qr

end Tree
end Paper7.DNNF.OrdinaryTree

#print axioms Paper7.DNNF.OrdinaryTree.Tree.partition_spec
#print axioms Paper7.DNNF.OrdinaryTree.Tree.check_spec
#print axioms Paper7.DNNF.OrdinaryTree.Tree.prepare_tree
#print axioms Paper7.DNNF.OrdinaryTree.Tree.prepare_bound
