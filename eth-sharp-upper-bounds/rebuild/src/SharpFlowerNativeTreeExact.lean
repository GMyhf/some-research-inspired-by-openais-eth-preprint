import SharpFlowerCanonicalChildrenExact

set_option autoImplicit false
noncomputable section
namespace ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
open Paper7 Paper7.MainSparse ETHSharpOuter.SparseDfs
local notation "OWalk" => Paper7.MainUniform.SparseOrder.Walk
variable {k : ℕ}

/-- These are the exact normalized row packets that the native selector
would put on the stack. The opaque retained tail and accumulator may be
set independently by the DFS driver. -/
def Legal.child (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) (safe : clean x.form) (b : Bool) :
    Legal (k:=k) :=
  let c := ((x.packet.positive h).fork split).raw.childExport
  let vals := x.child_invariants h split safe
  let rr : { s : List (Finset (Fin (2*x.vars))) //
      (∀ C∈s, (C : Finset (Fin (2*x.vars))).card≤k) ∧
      (∀ C∈s, ∀ D∈s, ¬D ⊂ C) } :=
    if b then ⟨c.right,vals.2.1,vals.2.2.2.1⟩
    else ⟨c.left,vals.1,vals.2.2.1⟩
  ⟨x.vars,x.M,x.mpos,x.fuel-1,x.rest,x.add,rr.val,rr.prop.1,rr.prop.2⟩

theorem Legal.child_form (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) (safe : clean x.form) (b : Bool) :
    let w := (x.packet.positive h).x.winner
    let p := (w.digits.target, transportClause (actualLitEquiv x.vars) (heart k w.hearth))
    (x.child h split safe b).form = Paper7.MainSparse.child x.form p b := by
  intro w p
  have d := x.child_correspondence h split
  cases b
  · exact d.1
  · exact d.2

theorem Legal.child_clean (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) (safe : clean x.form) (b : Bool) :
    clean ((x.child h split safe b).form) := by
  have d := x.child_invariants h split safe
  cases b
  · exact d.2.2.2.2.1
  · exact d.2.2.2.2.2

theorem Legal.child_fuel (x : Legal (k:=k)) (h : x.packet.ready)
    (split : (x.packet.positive h).good) (safe : clean x.form) (b : Bool) :
    (x.child h split safe b).fuel=x.fuel-1 := by cases b <;> rfl

/-- The optimal refinement tree uses only live native branches and exact
output children. It is proof-only; the driver does not print or keep it. -/
inductive NativeTree : (x : Legal (k:=k)) → Paper7.MainSparse.Tree (Fin x.vars) → Prop
  | leaf (x : Legal (k:=k)) (terminal : ∀ c H, ¬violation x.form x.M c H) :
      NativeTree x (.leaf x.form)
  | fork (x : Legal (k:=k)) (h : x.packet.ready)
      (split : (x.packet.positive h).good) (safe : clean x.form)
      (u v : Paper7.MainSparse.Tree (Fin x.vars))
      (left : NativeTree (x.child h split safe false) u)
      (right : NativeTree (x.child h split safe true) v) :
      NativeTree x (.branch u v)

theorem NativeTree.optimal {x : Legal (k:=k)} {T} (t : NativeTree x T) :
    OptimalTree x.M x.form T := by
  induction t with
  | leaf y term => exact .leaf y.form term
  | fork y h split safe u v _ _ l r =>
    have ok := y.live_optimum h split
    rw [y.child_form h split safe false] at l
    rw [y.child_form h split safe true] at r
    exact .fork ok l r

/-- Every reachable canonical sparse packet has a complete native witness
tree at its actual residual fuel. The saturated case uses the genuine
arbitrary-optimal prefix invariant at the original root, not a new limit
for a child formula or a free extra callback. -/
theorem Legal.reachable_native_tree (x : Legal (k:=k))
    (initial : Form (Fin x.vars)) (first : antichain initial) (safe₀ : clean initial)
    (wide : widthAtMost initial k) (safe : clean x.form) (M2 : 2≤x.M)
    {es B} (walk : OWalk initial x.M es x.form B)
    (cap : depthConstant k x.M*x.vars ≤ es.length+x.fuel) :
    ∃ T, NativeTree x T := by
  classical
  generalize fEq : x.fuel = f
  induction f using Nat.strong_induction_on generalizing x with
  | h f IH =>
    by_cases terminal : ∀ c H, ¬violation x.form x.M c H
    · exact ⟨_,.leaf x terminal⟩
    · have ready : x.packet.ready := by
        by_contra notReady
        exact terminal (x.not_ready_terminal (fun zero=>by
          apply saturated_terminal first safe₀ wide M2 walk
          simpa only [Fintype.card_fin,zero,Nat.add_zero] using cap) notReady)
      have split : (x.packet.positive ready).good := by
        apply x.branch_on_live_nonterminal ready
        push_neg at terminal
        exact terminal
      have native (b : Bool) :
          ∃ T, NativeTree (x.child ready split safe b) T := by
        cases b
        · let y := x.child ready split safe false
          have less : y.fuel<f := by
            change x.fuel-1<f
            have pp : 0<x.fuel := ready.1
            omega
          have ok := x.live_optimum ready split
          have next := Paper7.MainUniform.SparseOrder.Walk.step walk ok false
          have same := x.child_form ready split safe false
          change y.form=_ at same
          rw [←same] at next
          apply IH y.fuel less y initial first safe₀ wide (x.child_clean ready split safe false) M2 next
          · change depthConstant k x.M*x.vars ≤ (_::_).length+(x.fuel-1)
            have pp : 0<x.fuel := ready.1
            simp only [List.length_cons]
            omega
          · rfl
        · let y := x.child ready split safe true
          have less : y.fuel<f := by
            change x.fuel-1<f
            have pp : 0<x.fuel := ready.1
            omega
          have ok := x.live_optimum ready split
          have next := Paper7.MainUniform.SparseOrder.Walk.step walk ok true
          have same := x.child_form ready split safe true
          change y.form=_ at same
          rw [←same] at next
          apply IH y.fuel less y initial first safe₀ wide (x.child_clean ready split safe true) M2 next
          · change depthConstant k x.M*x.vars ≤ (_::_).length+(x.fuel-1)
            have pp : 0<x.fuel := ready.1
            simp only [List.length_cons]
            omega
          · rfl
      obtain ⟨l,lp⟩ := native false
      obtain ⟨r,rp⟩ := native true
      exact ⟨_,.fork x ready split safe l r lp rp⟩

#print axioms Legal.reachable_native_tree
#print axioms NativeTree.optimal
#print axioms Legal.child_form
#print axioms Legal.child_clean
#print axioms Legal.child_fuel
end ETHSharpOuter.SparseDfs.Flower.CanonicalStreamExact
