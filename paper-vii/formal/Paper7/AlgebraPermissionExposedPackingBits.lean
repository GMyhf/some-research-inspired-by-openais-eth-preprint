import Paper7.AlgebraPermissionExposedGrid4
import Paper7.AlgebraPermissionExposedFirstFitThreshold

/-! The chronological bits for each source occurrence are the fit row,
the unique selected-column row, and all unary load rows after the two
real endpoints have been placed. The original endpoint bits are below
the start of this table. -/
namespace Paper7.PermissionExposedPackingBits
open PermissionExposedFirstFit PermissionExposedGrid4
open WordSimulation.MultiTape.BooleanTree
variable {q:ℕ} [NeZero q]

def data (x q i a r:ℕ):=x+(2*i+a)*q+r
def place (b q R i h c t:ℕ):=index b (q+2) q R i h c t
def values (R:ℕ) (es:ℕ→Pair q) (i h col t:ℕ):Bool:=
  if hc:col<q then
    let c:Fin q:=⟨col,hc⟩
    if h=0 then decide (fits R (state R es i) (es i) c)
    else if h=1 then decide (c=color R es i)
    else if hr:h-2<q then decide (t<state R es (i+1) ⟨h-2,hr⟩ c) else false
  else false
def model (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q):ℤ→Bool:=
  Cuboid.view m b (q+2) (q*R) (fun i h j=>values R es i h (j/R) (j%R))

theorem offset_lt (q R c t:ℕ) (hc:c<q) (ht:t<R):c*R+t<q*R:=by
  have bound:=Nat.mul_le_mul_right R hc
  rw [Nat.succ_mul] at bound;omega
theorem before_base (b q R i h c t:ℕ):b≤place b q R i h c t:=by unfold place index;omega
theorem before_level (b q R i h c t h' c' t':ℕ) (hc:c<q) (ht:t<R) (earlier:h<h'):
    place b q R i h c t<place b q R i h' c' t':=by
  have w:=offset_lt q R c t hc ht
  have bound:=Nat.mul_le_mul_right (q*R) earlier
  rw [Nat.succ_mul] at bound;unfold place index;omega
theorem before_time (b q R i h c t h' c' t':ℕ) (hh:h<q+2) (hc:c<q) (ht:t<R):
    place b q R i h c t<place b q R (i+1) h' c' t':=by
  have a:=Cuboid.before_next b (q+2) (q*R) i h (c*R+t) h' (c'*R+t') hh (offset_lt q R c t hc ht)
  simpa only [place,index,Cuboid.index,Nat.add_assoc] using a

theorem prior (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q):agree b m (model m b R es):=Cuboid.view_before m b (q+2) (q*R) _
theorem cell (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q) (i h:ℕ) (c:Fin q) (t:ℕ) (hh:h<q+2) (ht:t<R):
    model m b R es (place b q R i h c t)=values R es i h c.val t:=by
  have e:place b q R i h c t=Cuboid.index b (q+2) (q*R) i h (c.val*R+t):=by
    simp only [place,index,Cuboid.index,Nat.add_assoc]
  rw [e,model,Cuboid.view_cell _ _ _ _ _ _ _ _ hh (offset_lt q R c.val t c.isLt ht)]
  rw [(Cuboid.radix c.val t R ht).1,(Cuboid.radix c.val t R ht).2]

theorem fit_cell (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q) (i:ℕ) (c:Fin q) (t:ℕ) (ht:t<R):
    model m b R es (place b q R i 0 c t)=decide (fits R (state R es i) (es i) c):=by
  rw [cell _ _ _ _ _ _ _ _ (by omega) ht];simp [values,c.isLt]
theorem selected_cell (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q) (i:ℕ) (c:Fin q) (t:ℕ) (ht:t<R):
    model m b R es (place b q R i 1 c t)=decide (c=color R es i):=by
  rw [cell _ _ _ _ _ _ _ _ (by omega) ht];simp [values,c.isLt]
theorem load_cell (m:ℤ→Bool) (b R:ℕ) (es:ℕ→Pair q) (i:ℕ) (r c:Fin q) (t:ℕ) (ht:t<R):
    model m b R es (place b q R i (r.val+2) c t)=decide (t<state R es (i+1) r c):=by
  rw [cell _ _ _ _ _ _ _ _ (by omega) ht]
  simp [values,r.isLt,c.isLt]

#print axioms fit_cell
#print axioms load_cell
end Paper7.PermissionExposedPackingBits
