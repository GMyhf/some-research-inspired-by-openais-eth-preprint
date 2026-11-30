import Paper7.DNNFOriginalBitTable
import Paper7.DNNFOriginalSourceFile

/-! Circuit realization of the original clause-placement decisions. All
variable-name occurrences in the parsed primal decomposition and each
literal address enter as ordinary bit wires. Public topology alone determines
which fixed-width equality and conjunction circuits have to be built. -/
namespace Paper7.DNNF.OrdinaryTree.BitRows
open WordSimulation WordSimulation.Arithmetic DefinitionalCNF
open OrdinarySource

abbrev Name (I : Type) (a : ℕ) := Fin a→I

def nameMember {I : Type} {a : ℕ} (x : Name I a) : List (Name I a) → Block I Unit
  | [] => .constant false
  | y::ys => Block.combine (· || ·) (Block.equal a x y) (nameMember x ys)

theorem nameMember_correct {I : Type} {a : ℕ} (v : I→Bool) (x : Name I a) (ys : List (Name I a)) :
    (nameMember x ys).run v () = decide (keyValue v x ∈ ys.map (keyValue v)) := by
  induction ys with
  | nil => simp [nameMember,Block.run]
  | cons y ys ih =>
    simp only [nameMember,Block.run_combine,eq_key,ih,List.map_cons,List.mem_cons]
    apply Bool.eq_iff_iff.mpr
    simp

theorem nameMember_cost {I : Type} {a : ℕ} (x : Name I a) (ys : List (Name I a)) :
    (nameMember x ys).gates = ys.length*(2*a+2)+1 := by
  induction ys with
  | nil => simp [nameMember,Block.gates]
  | cons y ys ih =>
    simp only [nameMember,Block.gates_combine,Block.gates_equal,ih,List.length_cons]
    rw [Nat.succ_mul ys.length]
    omega

def included {I : Type} {a : ℕ} (ys : List (Name I a)) : List (Signed I a) → Block I Unit
  | [] => .constant true
  | l::ls => Block.combine (· && ·) (nameMember l.key ys) (included ys ls)

theorem included_correct {I : Type} {a : ℕ} (v : I→Bool) (ys : List (Name I a)) (ls : List (Signed I a)) :
    (included ys ls).run v () = true ↔ clauseVars (ls.map (actual v)) ⊆ (ys.map (keyValue v)).toFinset := by
  induction ls with
  | nil => simp [included,Block.run,clauseVars]
  | cons l ls ih =>
    rw [included,Block.run_combine,Bool.and_eq_true,nameMember_correct,decide_eq_true_eq,ih]
    simp [clauseVars,actual,Finset.insert_subset_iff]

theorem included_cost {I : Type} {a : ℕ} (ys : List (Name I a)) (ls : List (Signed I a)) :
    (included ys ls).gates = ls.length*(ys.length*(2*a+2)+2)+1 := by
  induction ls with
  | nil => simp [included,Block.gates]
  | cons l ls ih =>
    simp only [included,Block.gates_combine,nameMember_cost,ih,List.length_cons]
    rw [Nat.succ_mul ls.length]
    omega

def occurrences : Shape α → List α
  | .bag b => b
  | .attach l r => occurrences l ++ occurrences r

def actualTree {I : Type} {a : ℕ} (v : I→Bool) : Shape (Name I a) → Tree (BitVec a)
  | .bag b => .single ⟨(b.map (keyValue v)).toFinset,∅⟩
  | .attach l r => .attach (actualTree v l) (actualTree v r)

theorem scope_occurrences {I : Type} {a : ℕ} (v : I→Bool) (s : Shape (Name I a)) :
    (actualTree v s).scope = ((occurrences s).map (keyValue v)).toFinset := by
  induction s with
  | bag => rfl
  | attach l r hl hr => simp [actualTree,Tree.scope,occurrences,hl,hr]

def Site : Shape α → Type
  | .bag _ => Unit
  | .attach l r => Site l ⊕ Site r

def siteOf {I : Type} {a : ℕ} (v : I→Bool) :
    (s : Shape (Name I a)) → Site s → (actualTree v s).Vertex
  | .bag _,_ => ()
  | .attach l r,i => Sum.map (siteOf v l) (siteOf v r) i

/-- For one requested bag test,
read the decisions on its unique path and compare each with the branch to
that bag. This uses no assumption that a whole source clause was located. -/
def path {I : Type} {a : ℕ} (l : List (Signed I a)) :
    (s : Shape (Name I a)) → Site s → Block I Unit
  | .bag _,_ => .constant true
  | .attach p _,.inl i => Block.combine (· && ·) (included (occurrences p) l) (path l p i)
  | .attach p q,.inr j => Block.combine (fun test rest => !test && rest)
      (included (occurrences p) l) (path l q j)

theorem path_correct {I : Type} {a : ℕ} (v : I→Bool) (l : List (Signed I a))
    (s : Shape (Name I a)) (i : Site s) :
    (path l s i).run v () = true ↔
      (actualTree v s).locate (clauseVars (l.map (actual v))) = siteOf v s i := by
  induction s with
  | bag => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | attach p q hp hq =>
    have test := included_correct v (occurrences p) l
    rw [←scope_occurrences v p] at test
    cases i with
    | inl i =>
      by_cases h : clauseVars (l.map (actual v)) ⊆ (actualTree v p).scope
      · simp [path,Block.run_combine,test.mpr h,hp,actualTree,Tree.locate,siteOf,h]
        exact Sum.inl.injEq .. |>.to_iff.symm
      · have no : (included (occurrences p) l).run v () = false := Bool.eq_false_iff.mpr (fun y => h (test.mp y))
        simp [path,Block.run_combine,no,actualTree,Tree.locate,siteOf,h]
    | inr j =>
      by_cases h : clauseVars (l.map (actual v)) ⊆ (actualTree v p).scope
      · simp [path,Block.run_combine,test.mpr h,actualTree,Tree.locate,siteOf,h]
      · have no : (included (occurrences p) l).run v () = false := Bool.eq_false_iff.mpr (fun y => h (test.mp y))
        simp [path,Block.run_combine,no,hq,actualTree,Tree.locate,siteOf,h]
        exact Sum.inr.injEq .. |>.to_iff.symm

def height : Shape α → ℕ
  | .bag _ => 0
  | .attach p q => max (height p) (height q)+1

theorem path_cost {I : Type} {a : ℕ} (l : List (Signed I a)) (s : Shape (Name I a)) (i : Site s) :
    (path l s i).gates ≤ 1+height s*(l.length*((occurrences s).length*(2*a+2)+2)+2) := by
  induction s with
  | bag => simp [path,height,Block.gates]
  | attach p q hp hq =>
    let factor (n : ℕ) := l.length*(n*(2*a+2)+2)+2
    have mono {u z : ℕ} (le : u≤z) : factor u≤factor z := by unfold factor; gcongr
    let all := (occurrences p).length + (occurrences q).length
    have lbound : factor (occurrences p).length ≤ factor all := mono (Nat.le_add_right _ _)
    have rbound : factor (occurrences q).length ≤ factor all := mono (Nat.le_add_left _ _)
    cases i with
    | inl i =>
      have tail := hp i
      have bound := Nat.mul_le_mul (le_max_left (height p) (height q)) lbound
      change _ ≤ 1+(max (height p) (height q)+1)*_
      simp only [path,Block.gates_combine,included_cost,occurrences,List.length_append]
      rw [Nat.succ_mul (max (height p) (height q))]
      change height p*factor (occurrences p).length ≤ _ at bound
      dsimp only [factor,all] at bound lbound
      omega
    | inr j =>
      have tail := hq j
      have bound := Nat.mul_le_mul (le_max_right (height p) (height q)) rbound
      change _ ≤ 1+(max (height p) (height q)+1)*_
      simp only [path,Block.gates_combine,included_cost,occurrences,List.length_append]
      rw [Nat.succ_mul (max (height p) (height q))]
      dsimp only [factor,all] at bound lbound
      omega

end Paper7.DNNF.OrdinaryTree.BitRows
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.path_correct
#print axioms Paper7.DNNF.OrdinaryTree.BitRows.path_cost
