import Paper7.NativeDfsStoredPacketPins
import Paper7.DenseRootPacketStream

/-! Dividing the full retained edge assignments by their actual newly
created packet endpoint yields the increasing compact port order frozen
by the source. Each compact Boolean word appears once. -/
noncomputable section
namespace Paper7.DenseChild
open NativeDfsNetwork.PortWords NativePhysicalSlots
open CircuitBlocks.Boundary.BlockEntry NativeDfsLeaf
open scoped BigOperators
variable {m B : ℕ} (owner : Fin m→Fin B)

abbrev portCount (k : Fin B) := (slots (incidents owner k)).length
def position (k : Fin B) : Fin (portCount owner k) ≃ {j : Fin m // owner j=k} :=
  Equiv.ofBijective (edgeAt owner k) ⟨(edge_strict owner k).injective,edge_onto owner k⟩
def split : (Fin m→Bool) ≃ ((k : Fin B)→Fin (portCount owner k)→Bool) where
  toFun X k i:=X (position owner k i).val
  invFun W j:=W (owner j) ((position owner (owner j)).symm ⟨j,rfl⟩)
  left_inv X:=by
    funext j
    exact congrArg (fun t:{e : Fin m // owner e=owner j}=>X t.val) ((position owner (owner j)).apply_symm_apply ⟨j,rfl⟩)
  right_inv W:=by
    funext k i
    let restrict := fun (k : Fin B) (j : {j : Fin m // owner j=k})=>W k ((position owner k).symm j)
    have at_ (k : Fin B) (j : {j : Fin m // owner j=k}) : restrict (owner j.val) ⟨j.val,rfl⟩=restrict k j := by
      obtain ⟨e,rfl⟩:=j;rfl
    exact (at_ k (position owner k i)).trans (congrArg (W k) ((position owner k).symm_apply_apply i))

theorem port_word (X : Fin m→Bool) (k : Fin B) :
    word owner k X=List.ofFn (split owner X k) := by
  change (slots (incidents owner k)).map X=List.ofFn (X ∘ (slots (incidents owner k)).get)
  rw [←List.map_ofFn,List.ofFn_get]

variable {R : Type} [CommRing R]
def term (q : Fin m→Bool→R) (table : Fin B→List Bool→R) (k : Fin B) (w : Fin (portCount owner k)→Bool) :=
  (∏i,q (position owner k i).val (w i))*table k (List.ofFn w)

theorem by_port (q : Fin m→Bool→R) (X : Fin m→Bool) :
    (∏j,q j (X j))=∏k,∏i,q (position owner k i).val ((split owner X k) i) := by
  let f:=fun j : Fin m=>q j (X j)
  rw [←(Equiv.sigmaFiberEquiv owner).prod_comp f,Fintype.prod_sigma]
  apply Finset.prod_congr rfl;intro k _
  exact ((position owner k).prod_comp (fun i=>f i.val)).symm

theorem packet_sum (q : Fin m→Bool→R) (table : Fin B→List Bool→R) :
    (∑X : Fin m→Bool,(∏j,q j (X j))*∏k,table k (word owner k X))=
      ∏k,∑h : Fin (2^portCount owner k), term owner q table k (digits (portCount owner k) h.val) := by
  have one (X : Fin m→Bool) : (∏j,q j (X j))*∏k,table k (word owner k X)=
       ∏k,term owner q table k ((split owner X) k) := by
    simp only [term,Finset.prod_mul_distrib,by_port owner q X,port_word owner X]
  rw [funext one,←(split owner).symm.sum_comp]
  simp only [Equiv.apply_symm_apply,←Fintype.prod_sum]
  apply Finset.prod_congr rfl;intro k _
  exact ((digitOrder (portCount owner k)).sum_comp (term owner q table k)).symm

end Paper7.DenseChild
#print axioms Paper7.DenseChild.packet_sum
