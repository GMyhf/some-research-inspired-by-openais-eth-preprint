import Paper7.WordMultiTapeFormulaCuboid

/-! Decode a physical linear address into time, level and ordinal.
The old memory below the new table is preserved at every address. -/
namespace Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid

def view (old : ℤ→Bool) (b H W : ℕ) (f : ℕ→ℕ→ℕ→Bool) (z : ℤ) : Bool:=
  if (b:ℤ)≤z then
    let n:=z.toNat-b
    f (n/W/H) (n/W%H) (n%W)
  else old z

theorem view_before (old : ℤ→Bool) (b H W : ℕ) (f : ℕ→ℕ→ℕ→Bool) :
    agree b old (view old b H W f):=by
  intro i hi;simp only [view,Int.ofNat_le,if_neg (Nat.not_le_of_lt hi)]

theorem radix (x y p : ℕ) (small : y<p) :
    (x*p+y)/p=x ∧ (x*p+y)%p=y:=by
  have pos:=Nat.zero_lt_of_lt small
  rw [Nat.add_comm (x*p),Nat.mul_comm x,Nat.add_mul_div_left _ _ pos,Nat.div_eq_of_lt small,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact ⟨rfl,rfl⟩

theorem view_cell (old : ℤ→Bool) (b H W : ℕ) (f : ℕ→ℕ→ℕ→Bool) (t h j : ℕ) (hh : h<H) (hj : j<W) :
    view old b H W f (index b H W t h j)=f t h j:=by
  have before : b ≤ index b H W t h j:=by unfold index;omega
  have loc : index b H W t h j-b=(t*H+h)*W+j:=by
    unfold index
    rw [Nat.add_mul,Nat.mul_assoc]
    omega
  simp only [view,Int.ofNat_le,if_pos before,Int.toNat_natCast,loc,(radix _ _ _ hj).1,(radix _ _ _ hj).2,
    (radix _ _ _ hh).1,(radix _ _ _ hh).2]

theorem level_end (b H W t h j : ℕ) (hh : h<H) (hj : j<W) :
    index b H W t h j<b+(t+1)*(H*W):=by
  have high:=Nat.mul_le_mul_right W hh
  rw [Nat.succ_mul] at high
  unfold index
  rw [Nat.succ_mul]
  omega

theorem before_next (b H W t h j h' j' : ℕ) (hh : h<H) (hj : j<W) :
    index b H W t h j < index b H W (t+1) h' j':=by
  have :=level_end b H W t h j hh hj
  unfold index at *;omega

end Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid
#print axioms Paper7.WordSimulation.MultiTape.BooleanTree.Cuboid.view_cell
