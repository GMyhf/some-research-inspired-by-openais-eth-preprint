import Paper7.AlgebraPermissionBridgeChargedRun

/-! Explicit aggregate bound for the variable-shape recursion. Each actual
split partitions its labelled vertices and both children are nonempty.
No tree or a bound on its height is supplied to the algorithm. -/
namespace Paper7.PermissionBridgeChargedCost
open Finset WordSimulation BinaryPanel PermissionBridgeReach PermissionBridgeFind PermissionBridgeGateNode
  PermissionBridgeGateSearch PermissionBridgeGateReach PermissionBridgeGateLeaf PermissionBridgeSplit
  PermissionBridgeWords PermissionBridgeChargedRun

variable {V:Type} [Fintype V] [LinearOrder V] (G:Graph V)

def spent (N:ℕ)(a d:V):ℕ:=(classify G N a d).gates+(pairs V).length*((flags (n:=Fintype.card V) none).length+1)+cutBudget (Fintype.card V)

theorem local_cost (N:ℕ)(a d:V)(size:Fintype.card V≤N):
    spent G N a d+(3*width N+gateBudget (width N))≤perNode N (width N):=by
  have small: (classify G N a d).gates≤nodeBudget (Fintype.card V) (width N):=count_cost .. 
  have h:=Nat.add_le_add small (search_cost (V:=V))
  exact (Nat.add_le_add_right (Nat.add_le_add_right h _) _).trans (monotone size (le_refl (width N)))

theorem cost (N f:ℕ):∀{V:Type}[Fintype V][LinearOrder V](G:Graph V)(a d:V),Fintype.card V≤N→
    (execute N f G a d).gates+perNode N (width N)≤(2*Fintype.card V)*perNode N (width N):=by
  induction f with
  | zero=>
    intro V _ _ G a d sub
    have bound:=local_cost G N a d sub
    have pos:=Fintype.card_pos_iff.mpr ⟨a⟩
    have h:2*perNode N (width N)≤(2*Fintype.card V)*perNode N (width N):=Nat.mul_le_mul_right _ (by omega)
    apply le_trans _ h
    change (classify G N a d).gates+_≤_
    unfold spent at bound;omega
  | succ f ih=>
    intro V _ _ G a d sub
    let n:=Fintype.card V;let w:=width N;let B:=perNode N w;let s:=spent G N a d
    have paid:s+(3*w+gateBudget w)≤B:=local_cost G N a d sub
    have pos:0<n:=Fintype.card_pos_iff.mpr ⟨a⟩
    have small:s+0+B≤2*n*B:=(by have h:2*B≤2*n*B:=Nat.mul_le_mul_right B (by omega);omega)
    rw [execute]
    change s+Work.gates _+B≤2*n*B
    split
    next=>exact small
    next=>
      split
      next=>exact small
      next e _=>
        let C:=cut G a e.val.1 e.val.2 e.property
        simp only [step]
        split
        next=>exact small
        next out=>
          split
          next=>
            let Ga:Graph C.S:=restricted G
            let Gd:Graph {x:V//x∉C.S}:=restricted G
            let a':C.S:=⟨a,C.start⟩
            let d':{x:V//x∉C.S}:=⟨d,out⟩
            let l:=execute N f Ga a' C.u
            let r:=execute N f Gd C.v d'
            have sm:=smaller G a C
            have left:l.gates+B≤(2*Fintype.card C.S)*B:=ih Ga a' C.u (sm.1.le.trans sub)
            have right:r.gates+B≤(2*Fintype.card {x:V//x∉C.S})*B:=ih Gd C.v d' (sm.2.le.trans sub)
            have join:=combine_cost w l r
            change s+(combine w l r).gates+B≤2*n*B
            calc
              _≤(l.gates+B)+(r.gates+B):=by omega
              _≤_:=Nat.add_le_add left right
              _=(2*n)*B:=by rw [←Nat.add_mul,←Nat.mul_add,sizes G a C]
          next=>exact small

theorem width_polynomial (n:ℕ):width n≤n*(n+2)+1:=by
  unfold width;gcongr
  exact (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.le_of_lt (Nat.lt_two_pow_self))

theorem total (N f:ℕ)(a d:V)(fit:Fintype.card V≤N):
    (execute N f G a d).gates≤2*N*perNode N (N*(N+2)+1):=by
  have h:=cost N f G a d fit
  have m:=monotone (le_refl N) (width_polynomial N)
  exact (Nat.le_add_right _ _).trans (h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 fit) m))

#print axioms local_cost
#print axioms cost
#print axioms total
end Paper7.PermissionBridgeChargedCost
