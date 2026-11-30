import Paper7.AlgebraPermissionBridgeMarked

/-! Quantitative one-query bound: each uncertain vertex is charged at
most once, even when the algorithm selected bridges different from the
physical construction. No query is made when the plan contains none. -/
namespace Paper7.PermissionBridgeOracleBudget
open PermissionBridgeReach PermissionBridgeFind PermissionBridgeLeaf PermissionBridgeSplit
  PermissionBridgeQuery PermissionBridgeMarked PermissionBridgeOraclePlan

variable {V:Type} [Fintype V] [LinearOrder V]

theorem bound : ∀(n:ℕ){V:Type}[Fintype V][LinearOrder V](G:Graph V)(level:V→ℕ)(bad:V→Bool),Partial G level bad→
    Fintype.card V≤n→∀a d:V,arity (run n G a d)≤mass bad := by
  intro n;induction n with
  | zero=>intro V _ _ G level bad law size a d;have pos:=Fintype.card_pos_iff.mpr ⟨a⟩;omega
  | succ n ih=>
    intro V _ _ G level bad law size a d;rw [run];split
    next k h=>exact Nat.zero_le _
    next unknown_=>
      split
      next stuck=>
        have all:=PermissionBridgeMarked.unknown G level bad law a d unknown_ stuck
        exact (full bad all).symm.le
      next e found=>
        let C:=orient G a e.val.1 e.val.2 e.property
        dsimp only;split
        next=>exact Nat.zero_le _
        next out=>split
                  next arc=>
                    let l:C.S↪V:=Function.Embedding.subtype _
                    let r:{x:V//x∉C.S}↪V:=Function.Embedding.subtype _
                    obtain ⟨smL,smR⟩:=smaller G a C
                    have hb1:=ih (restricted G) (level ∘ l) (bad ∘ l) (inherit G level bad law l) (by omega) ⟨a,C.start⟩ C.u
                    have hb2:=ih (restricted G) (level ∘ r) (bad ∘ r) (inherit G level bad law r) (by omega) C.v ⟨d,out⟩
                    rw [merge_arity]
                    exact (Nat.add_le_add hb1 hb2).trans_eq (split_mass bad C.S)
                  next=>exact Nat.zero_le _

#print axioms bound
end Paper7.PermissionBridgeOracleBudget
