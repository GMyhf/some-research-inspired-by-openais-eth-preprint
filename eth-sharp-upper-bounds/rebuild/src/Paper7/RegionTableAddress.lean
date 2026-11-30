import Paper7.RegionHierarchyDemand
import Paper7.FiniteThreshold
import Paper7.WordMultiTapeBinaryInput

namespace Paper7.RegionHierarchy.Tables
open FiniteThreshold

def field (width value:ℕ):List Bool:=List.ofFn (digits width value)
theorem field_len (width value:ℕ):(field width value).length=width:=List.length_ofFn

theorem field_inj (width x y:ℕ) (hx:x<2^width) (hy:y<2^width) (eq:field width x=field width y):x=y:=by
  have same:digits width x=digits width y:=List.ofFn_inj.mp eq
  rw [←number_digits width x hx,←number_digits width y hy,same]

/-- A leading one makes the bit-string a canonical natural RAM address.
The two public fields have fixed width. Only the private interface varies. -/
def address (U:ℕ) {a:Fin n→ℕ} (v:Fin n) (x:Interface a v) (j:ℕ):List Bool:=
  true::(field U.size v.val++field U.size j++List.ofFn x)

theorem address_len (U:ℕ) {a:Fin n→ℕ} (v:Fin n) (x:Interface a v) (j:ℕ):
    (address U v x j).length=1+2*U.size+a v:=by simp [address,field_len];omega

theorem split_equal (p q r s:List Bool) (sz:p.length=q.length) (eq:p++r=q++s):p=q ∧ r=s:=by
  have H:=congrArg (List.take p.length) eq
  have L:List.take p.length (p++r)=p:=by simp
  have R:List.take p.length (q++s)=q:=by rw [sz];simp
  have front:p=q:=L.symm.trans (H.trans R)
  subst q;exact ⟨rfl,List.append_cancel_left eq⟩

theorem address_name {a:Fin n→ℕ} (U:ℕ) (v u:Fin n) (x:Interface a v) (y:Interface a u) (j k:ℕ)
    (N:n≤U) (eq:address U v x j=address U u y k):v=u:=by
  have join:=List.cons.inj eq |>.2
  simp only [List.append_assoc] at join
  have left:=(split_equal _ _ _ _ (by simp only [field_len]) join).1
  have cap:=Nat.lt_size_self U
  exact Fin.ext (field_inj U.size v.val u.val ((v.isLt.trans_le N).trans cap) ((u.isLt.trans_le N).trans cap) left)

theorem address_bits {a:Fin n→ℕ} (U:ℕ) (v:Fin n) (x y:Interface a v) (j k:ℕ) (hj:j≤U) (hk:k≤U)
    (eq:address U v x j=address U v y k):x=y ∧ j=k:=by
  have both:=List.cons.inj eq |>.2
  simp only [List.append_assoc,List.append_cancel_left_eq] at both
  have parts:=split_equal _ _ _ _ (by simp only [field_len]) both
  exact ⟨List.ofFn_inj.mp parts.2,field_inj U.size _ _ (hj.trans_lt (Nat.lt_size_self U)) (hk.trans_lt (Nat.lt_size_self U)) parts.1⟩

theorem public_bits (U:ℕ):U.size≤U+1:=Nat.size_le.mpr ((Nat.le_succ U).trans_lt (show U+1<2^(U+1) from Nat.lt_two_pow_self))

theorem public_room (U:ℕ):2^U.size≤2*(U+1):=by
  by_cases e:U.size=0
  · rw [e];omega
  · have hi:U.size-1<U.size:=by omega
    have h:2^(U.size-1)≤U:=Nat.lt_size.mp hi
    rw [show U.size=(U.size-1)+1 by omega,pow_succ];omega

/-- Any natural named by an address for one entry fits the source table
budget, including the finite region and output-bit address fields. -/
theorem address_cells {a:Fin n→ℕ} (U:ℕ) (v:Fin n) (x:Interface a v) (j:ℕ):
    2^(address U v x j).length≤8*(U+1)^2*2^(a v):=by
  rw [address_len,pow_add,pow_add,show 2*U.size=U.size+U.size by omega,pow_add]
  have public_:=public_room U
  have prod_:=Nat.mul_le_mul public_ public_
  have cap:2^1*(2^U.size*2^U.size)≤8*(U+1)^2:=by nlinarith only [prod_]
  exact Nat.mul_le_mul_right _ cap

end Paper7.RegionHierarchy.Tables
#print axioms Paper7.RegionHierarchy.Tables.address_name
#print axioms Paper7.RegionHierarchy.Tables.address_bits
#print axioms Paper7.RegionHierarchy.Tables.address_cells

