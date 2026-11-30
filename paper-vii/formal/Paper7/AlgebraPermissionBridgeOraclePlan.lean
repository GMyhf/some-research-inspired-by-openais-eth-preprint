import Paper7.AlgebraPermissionBridgeQuery

/-! Form one query object, before making any oracle call, by multiplying
certified factors and gluing only the unknown endpoint instances. -/
namespace Paper7.PermissionBridgeOraclePlan
open Finset PermissionBridgeReach PermissionBridgeFind PermissionBridgeSplit PermissionBridgeLeaf PermissionBridgeQuery

abbrev Stop {V:Type} [Fintype V] [LinearOrder V](G:Graph V)(a d:V):Plan:=ask (encode G a d)

def run : (n:ℕ) → {V:Type} → [Fintype V] → [LinearOrder V] → Graph V → V → V → Plan
  | 0,_,_,_,G,a,d=>match leaf G a d with | some k=>known k | none=>Stop G a d
  | n+1,_,_,_,G,a,d=>
    match leaf G a d with
    | some k=>known k
    | none=>match find G with
      | none=>Stop G a d
      | some e=>
        let C:=orient G a e.val.1 e.val.2 e.property
        if hd:d∈C.S then known 0
        else if G C.u.val C.v.val then
          merge (run n (restricted G) (⟨a,C.start⟩:C.S) C.u)
            (run n (restricted G) C.v (⟨d,hd⟩:{x //x∉C.S}))
        else known 0

theorem known_answer (k:ℕ):answer (known k) value=k:=Nat.mul_one _

theorem stop_answer {V:Type} [Fintype V] [LinearOrder V](G:Graph V)(a d:V):answer (Stop G a d) value=Nat.card (Paths G a d):=
  (Nat.one_mul _).trans (encode_value G a d)

theorem sound : ∀(n:ℕ) {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)(a d:V),
    answer (run n G a d) value=Nat.card (Paths G a d) := by
  intro n;induction n with
  | zero=>
    intro V _ _ G a d;rw [run];split
    next k h=>exact (known_answer k).trans (PermissionBridgeLeaf.sound G a d k h)
    next=>exact stop_answer G a d
  | succ n ih=>
    intro V _ _ G a d;rw [run];split
    next k h=>exact (known_answer k).trans (PermissionBridgeLeaf.sound G a d k h)
    next unknown=>
      have width:3≤Fintype.card V:=by have :=PermissionBridgeEvaluator.large G a d unknown;omega
      split
      next=>exact stop_answer G a d
      next e found=>
        let C:=orient G a e.val.1 e.val.2 e.property
        dsimp only;split
        next hi=>
          letI:=zero_same G C.S C.u C.v C.crossing a d C.start width hi
          exact (known_answer _).trans (by simp)
        next out=>split
                  next yes=>rw [merge_answer,ih,ih];exact (product G C.S C.u C.v C.crossing a d C.start out width yes).symm
                  next no=>
                    letI:=zero_direction G C.S C.u C.v C.crossing a d C.start (Bool.eq_false_iff.mpr no)
                    exact (known_answer _).trans (by simp)

#print axioms sound
end Paper7.PermissionBridgeOraclePlan
