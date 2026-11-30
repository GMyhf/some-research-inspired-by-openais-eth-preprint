import Paper7.FinitePrecisionMarginals
import Paper7.CircuitBlocksLocalVerdict

/-! The original input representation replaces a q-colour edge by w
distinct binary wires. This preserves the assigned numerical partition,
including the order in the dense lookup, and gives the actual
wire count and arities by explicit equivalences. -/
noncomputable section
namespace Paper7.DenseBinarySource
open CircuitBlocks.Boundary.BlockEntry ProductContraction
open scoped BigOperators

variable {E V W : Type} [Fintype E] [Fintype V] [Fintype W] [DecidableEq E] [DecidableEq V] [DecidableEq W]
    (l:E→V) (r:E→W) (w:ℕ) {R:Type} [CommSemiring R]

def copies {V : Type} (owner:E→V) := owner ∘ (Prod.fst : E×Fin w→E)
def port {V : Type} (owner:E→V) (v:V) : Ports (copies w owner) v ≃ Ports owner v × Fin w where
  toFun j := (⟨j.val.1,j.property⟩,j.val.2)
  invFun j := ⟨(j.1.val,j.2),j.1.property⟩
  left_inv _:=rfl
  right_inv _:=rfl

def assignment : (E×Fin w→Bool) ≃ (E→Fin (2^w)) where
  toFun X e:=(digitOrder w).symm (fun k=>X (e,k))
  invFun q j:=digitOrder w (q j.1) j.2
  left_inv X:=by funext j;exact congrFun ((digitOrder w).apply_symm_apply _) j.2
  right_inv q:=by funext e;exact (digitOrder w).symm_apply_apply (q e)

def lookup {V : Type} (owner:E→V) (T:Tables owner (Fin (2^w)) R) : Tables (copies w owner) Bool R :=
  fun v X=>T v (fun e=>(digitOrder w).symm (fun k=>X ((port w owner v).symm (e,k))))

omit [DecidableEq V] [DecidableEq W] in
theorem contraction (T : Tables l (Fin (2^w)) R) (U : Tables r (Fin (2^w)) R) :
    partition (copies w l) (copies w r) (lookup w l T) (lookup w r U)=partition l r T U := by
  unfold partition
  rw [←(assignment (E:=E) w).sum_comp]
  rfl

omit [DecidableEq E] in
theorem edges : Fintype.card (E×Fin w)=w*Fintype.card E := by simp [Nat.mul_comm]

omit [Fintype V] [DecidableEq E] in
theorem arity (v:V) : Fintype.card (Ports (copies w l) v)=w*Fintype.card (Ports l v) := by
  rw [Fintype.card_congr (port w l v),Fintype.card_prod,Fintype.card_fin,Nat.mul_comm]

omit [Fintype V] in
theorem slots (v:V) : Fintype.card (Ports (copies w l) v→Bool)=(2^w)^Fintype.card (Ports l v) := by
  rw [Fintype.card_fun,Fintype.card_bool,arity,pow_mul]

end Paper7.DenseBinarySource
#print axioms Paper7.DenseBinarySource.contraction
#print axioms Paper7.DenseBinarySource.arity
#print axioms Paper7.DenseBinarySource.slots
