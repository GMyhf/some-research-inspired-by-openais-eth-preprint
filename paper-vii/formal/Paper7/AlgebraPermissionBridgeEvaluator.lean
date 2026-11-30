import Paper7.AlgebraPermissionBridgeFind
import Paper7.AlgebraPermissionBridgeLeaf

/-! One graph-only endpoint evaluator recursively cuts actual bridges.
It records every recursive call and distinguishes an unknown block from
a certified zero. Its accepted answer is the exact numerical path count. -/
namespace Paper7.PermissionBridgeEvaluator
open PermissionBridgeReach PermissionBridgeCycles PermissionBridgeFind PermissionBridgeSplit PermissionBridgeLocal PermissionBridgeLeaf

structure Result where
  answer:Option ℕ
  calls:ℕ

def merge (l r:Result):Result:=⟨do let x←l.answer;let y←r.answer;return x*y,1+l.calls+r.calls⟩

def run : (n:ℕ) → {V:Type} → [Fintype V] → [LinearOrder V] → Graph V → V → V → Result
  | 0,_,_,_,G,a,d=>⟨leaf G a d,1⟩
  | n+1,_,_,_,G,a,d=>
    match leaf G a d with
    | some x=>⟨some x,1⟩
    | none=>match find G with
      | none=>⟨none,1⟩
      | some e=>
        let C:=orient G a e.val.1 e.val.2 e.property
        if hd:d∈C.S then ⟨some 0,1⟩
        else if G C.u.val C.v.val then
          merge (run n (restricted G) (⟨a,C.start⟩:C.S) C.u)
            (run n (restricted G) C.v (⟨d,hd⟩:{x //x∉C.S}))
        else ⟨some 0,1⟩

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V) (a d:V)

theorem large (none_:leaf G a d=none):6<Fintype.card V:=by
  by_contra! small
  have raw:=(unknown G a d none_).2
  unfold localCount at raw;split at raw <;> simp_all

theorem sound : ∀(n:ℕ) {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)(a d:V)(k:ℕ),
    (run n G a d).answer=some k→k=Nat.card (Paths G a d) := by
  intro n;induction n with
  | zero=>intro V _ _ G a d k ok;exact PermissionBridgeLeaf.sound G a d k ok
  | succ n ih=>
    intro V _ _ G a d k ok
    rw [run] at ok
    split at ok
    next x h=>exact (Option.some.inj ok).symm.trans (PermissionBridgeLeaf.sound G a d x h)
    next unknown=>
      have width:3≤Fintype.card V:=by have :=large G a d unknown;omega
      split at ok
      next=>contradiction
      next e found=>
        let C:=orient G a e.val.1 e.val.2 e.property
        dsimp only at ok
        split at ok
        next endInside=>
          letI:=zero_same G C.S C.u C.v C.crossing a d C.start width endInside
          exact (Option.some.inj ok).symm.trans (by simp)
        next endOutside=>
          split at ok
          next arc=>
            let l:=run n (restricted G) (⟨a,C.start⟩:C.S) C.u
            let r:=run n (restricted G) C.v (⟨d,endOutside⟩:{x //x∉C.S})
            change (merge l r).answer=some k at ok
            cases hx:l.answer with
            | none=>simp [merge,hx] at ok
            | some x=>cases hy:r.answer with
              | none=>simp [merge,hx,hy] at ok
              | some y=>
                have num:x*y=k:=by simpa [merge,hx,hy] using ok
                exact num.symm.trans ((congrArg₂ (·*·) (ih _ _ _ x hx) (ih _ _ _ y hy)).trans
                  (product G C.S C.u C.v C.crossing a d C.start endOutside width arc).symm)
          next no=>
            letI:=zero_direction G C.S C.u C.v C.crossing a d C.start (Bool.eq_false_iff.mpr no)
            exact (Option.some.inj ok).symm.trans (by simp)

theorem call_bound : ∀(n:ℕ) {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)(a d:V),
    (run n G a d).calls+1≤2*Fintype.card V := by
  intro n;induction n with
  | zero=>intro V _ _ _ a _;have pos:=Fintype.card_pos_iff.mpr ⟨a⟩;change 1+1≤_;omega
  | succ n ih=>
    intro V _ _ G a d
    have pos:=Fintype.card_pos_iff.mpr ⟨a⟩
    rw [run]
    split
    next=>change 1+1≤_;omega
    next=>
      split
      next=>change 1+1≤_;omega
      next e _=>
        let C:=orient G a e.val.1 e.val.2 e.property
        dsimp only
        split
        next=>change 1+1≤_;omega
        next out=>
          split
          next=>
            have l:=ih (restricted G) (⟨a,C.start⟩:C.S) C.u
            have r:=ih (restricted G) C.v (⟨d,out⟩:{x//x∉C.S})
            have sum:=sizes G a C
            change 1+(run n (restricted G) (⟨a,C.start⟩:C.S) C.u).calls+(run n (restricted G) C.v (⟨d,out⟩:{x//x∉C.S})).calls+1≤_
            omega
          next=>change 1+1≤_;omega

#print axioms sound
#print axioms call_bound
end Paper7.PermissionBridgeEvaluator
