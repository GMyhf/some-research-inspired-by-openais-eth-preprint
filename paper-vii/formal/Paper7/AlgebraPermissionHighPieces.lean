import Paper7.AlgebraPermissionBridgeLocal
import Paper7.AlgebraPermissionBridgeProduct
import Paper7.AlgebraPermissionHighBit
import Paper7.AlgebraPermissionBalancedCut

/-! Actual endpoint path components with no count certificate. The
factorial and all auxiliary two-path multipliers are obtained by counting
these components and concatenating them at a single connector. -/
namespace Paper7.PermissionHighPieces
open PermissionBridgeReach PermissionBridgeCycles PermissionPathRelabel PermissionHighBit
open scoped Classical
noncomputable section

structure Piece where
  V : Type
  finite : Fintype V
  dec : DecidableEq V
  allow : V→V→Prop
  start : V
  stop : V

attribute [instance] Piece.finite Piece.dec

def paths (A:Piece):ℕ:=Nat.card (Endpoints A.allow A.start A.stop)
def size (A:Piece):ℕ:=Fintype.card A.V
def closed (A:Piece) : Graph A.V:=fun x y=>if x=A.stop then decide (y=A.start) else decide (A.allow x y)

def closure (A:Piece):Endpoints A.allow A.start A.stop≃Cycles (closed A) :=
  {toFun:=fun p=>⟨p.val,fun x=>by
      by_cases eq:x=A.stop
      · subst x;simp [closed,p.property.1]
      · simp [closed,eq,p.property.2 x eq]⟩
   invFun:=fun p=>⟨p.val,by simpa [closed] using p.property A.stop,
        fun x ne=>by simpa [closed,ne] using p.property x⟩
   left_inv:=fun _=>rfl,right_inv:=fun _=>rfl}

def join (A B:Piece):Piece:=
  ⟨A.V ⊕ B.V,inferInstance,inferInstance,PermissionBridgeOrder.chain A.allow B.allow A.stop B.start,.inl A.start,.inr B.stop⟩

theorem join_size (A B:Piece):size (join A B)=size A+size B:=Fintype.card_sum

theorem join_paths (A B:Piece):paths (join A B)=paths A*paths B:=by
  let e:=PermissionBridgeProduct.equiv A.allow B.allow A.start A.stop B.start B.stop
  exact (Nat.card_congr e).symm.trans (Nat.card_prod _ _)

def clique (n:ℕ):Piece:=
  let a:Fin (n+2):=0
  let d:Fin (n+2):=Fin.last (n+1)
  ⟨Fin (n+2),inferInstance,inferInstance,
    fun u v=>u≠d ∧ v≠a ∧ u≠v ∧ (u≠a ∨ v≠d),a,d⟩

theorem clique_size (n:ℕ):size (clique n)=n+2:=Fintype.card_fin _

theorem clique_paths (n:ℕ)(pos:1≤n):paths (clique n)=n.factorial:=by
  let A:=clique n
  let G:Graph A.V:=fun u v=>decide (A.allow u v)
  let e:=Equiv.subtypeEquivRight (p:=fun p:CycleCompletion.Spanning A.V=>p.val A.stop=A.start ∧ ∀x,x≠A.stop→A.allow x (p.val x))
    (q:=fun p=>p.val A.stop=A.start ∧ ∀x,x≠A.stop→G x (p.val x)=true) (fun p=>by simp only [G,decide_eq_true_eq])
  have order:3≤Fintype.card A.V:=by rw [show Fintype.card A.V=n+2 from clique_size n];omega
  have diff:A.start≠A.stop:=by change (0:Fin (n+2))≠Fin.last (n+1);intro q;have h:=congrArg Fin.val q;change 0=n+1 at h;omega
  have full:PermissionBridgeLocal.complete G A.start A.stop=true:=by
    apply decide_eq_true;intro x y xd ya xy uv;apply decide_eq_true;exact ⟨xd,ya,xy,uv⟩
  calc paths (clique n) = Nat.card (Endpoints (fun u v=>G u v=true) A.start A.stop) := Nat.card_congr e
       _ = (Fintype.card A.V-2).factorial := PermissionBridgeLocal.factorial G A.start A.stop diff order full
       _ = n.factorial := by rw [show Fintype.card A.V=n+2 from clique_size n,Nat.add_sub_cancel]

def fixed (j:ℕ):ℕ→Piece
  | 0=>clique j
  | n+1=>join (fixed j n) (clique 2)

theorem fixed_size (j h:ℕ):size (fixed j h)=j+2+4*h:=by
  induction h with
  | zero=>simp [fixed,clique_size]
  | succ h ih=>rw [fixed,join_size,ih,clique_size];omega

theorem fixed_paths (j h:ℕ)(pos:1≤j):paths (fixed j h)=j.factorial*2^h:=by
  induction h with
  | zero=>simp [fixed,clique_paths j pos]
  | succ h ih=>rw [fixed,join_paths,ih,clique_paths 2 (by decide),show (2:ℕ).factorial=2 by decide,pow_succ,Nat.mul_assoc]

#print axioms closure
#print axioms join_paths
#print axioms fixed_size
#print axioms fixed_paths
end
end Paper7.PermissionHighPieces
