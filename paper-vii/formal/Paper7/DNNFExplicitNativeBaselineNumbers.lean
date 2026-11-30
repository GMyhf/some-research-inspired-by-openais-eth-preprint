import Paper7.DNNFExplicitNativeChartSizes

/-! Original wires and ordinary positive fillers are enumerated in one
physical endpoint table. Each component's two sides are consecutive;
all old occurrence numbers remain in the source order. -/
namespace Paper7.DNNF.Explicit.CanonicalHost
open NativeLayout
variable (N:ℕ) [NeZero N]
abbrev HalfEdge:=(Wire N×Bool)⊕(Fin (pads N)×Bool)
theorem old_bound:wires N≤S N:=by
  have c:=PermissionBareWholeSlots.capacity_ (NativeLayout.capacity N) (wires N) (NativeLayout.capacity N)
    (endpointPair N) le_rfl (fitsOld N)
  replace c:=c.trans (array_single N);omega

theorem half_count:wires N+pads N=S N:=by rw [regular_count];have:=old_bound N;omega

def edgeIndex:HalfEdge N≃Fin (2*S N):=
  (NativeRename.spread.symm.trans ((((Equiv.sumCongr (wireId N) (Equiv.refl _)).trans finSumFinEquiv).prodCongr
    finTwoEquiv.symm).trans finProdFinEquiv)).trans (finCongr (by rw [half_count,Nat.mul_comm]))

theorem old_number (e:Wire N) (b:Bool):(edgeIndex N (.inl (e,b))).val=2*(wireId N e).val+b.toNat:=by
  cases b <;>change _+2*(wireId N e).val=2*(wireId N e).val+_ <;>rw [Nat.add_comm] <;>rfl
theorem pad_number (p:Fin (pads N)) (b:Bool):(edgeIndex N (.inr (p,b))).val=2*(wires N+p.val)+b.toNat:=by
  cases b <;>change _+2*(wires N+p.val)=2*(wires N+p.val)+_ <;>rw [Nat.add_comm] <;>rfl

noncomputable def halfSerial (j:ℕ):ℕ:=
  if h:j<2*S N then (halfID N (seats N ((edgeIndex N).symm ⟨j,h⟩))).val else 0

theorem serial (p:HalfEdge N):halfSerial N (edgeIndex N p).val=(halfID N (seats N p)).val:=by
  unfold halfSerial;rw [dif_pos (edgeIndex N p).isLt,Equiv.symm_apply_apply]

theorem fits_serial (j:ℕ) (hj:j<2*S N):halfSerial N j<2*S N:=by
  unfold halfSerial;rw [dif_pos hj]
  exact (halfID N (seats N ((edgeIndex N).symm ⟨j,hj⟩))).isLt.trans_eq (array_double N)

end Paper7.DNNF.Explicit.CanonicalHost
#print axioms Paper7.DNNF.Explicit.CanonicalHost.serial
