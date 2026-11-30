import Paper7.FinitePrecisionExposingRouting

/-! Reversing the physical numbering in every packet preserves both
full endpoint words and converts an actual preceding read into the
actual following read at the positive mesh node. -/

namespace Paper7.ExposureSeats

open SourceSeats ModeLabels NativeNetwork NativePackets NativeCauchy MeshRatio SubdivisionSpin
attribute [local instance] Classical.propDecidable

variable {a r b:ℕ}

theorem reversed_digit (i:Fin a) (x:Slot a) : digit i.val x.rev.val= !digit i.val x.val := by
  rw [digit_bit,digit_bit]
  have h:=BitVec.getElem_not (x:=BitVec.ofFin x) i.isLt
  simpa only [BitVec.getElem_eq_testBit_toNat,BitVec.toNat_not,BitVec.toNat_ofFin,Fin.val_rev,
    Nat.sub_sub,Nat.add_comm] using h

def reversePage (p:Page a r b) : Page a r b := (p.1.swap,p.2)

def reverseSeat (a r b:ℕ) : Seat a r b ≃ Seat a r b where
  toFun z:=(reversePage z.1,z.2.rev)
  invFun z:=(reversePage z.1,z.2.rev)
  left_inv z:=by simp [reversePage]
  right_inv z:=by simp [reversePage]

theorem reverse_cell (z:Seat a r b) : cell (reverseSeat a r b z)=cell z := by
  change turn z.2.rev z.1.1.swap=turn z.2 z.1.1
  apply Prod.ext <;> funext i <;> cases h:digit i.val z.2.val <;>
    simp only [turn,reversed_digit,h] <;> rfl

variable {R:Type} [CommRing R] (N:Net R) (e:Seat a r b ≃ N.E)

def revWires := (reverseSeat a r b).trans e

omit [CommRing R] in
theorem reverse_reads (ha:0<a) {x:N.E} {y:N.W}
    (read:Reads (pack N e) (prev a) x y) : Reads (pack N (revWires N e)) (origin a+1) x y := by
  obtain ⟨p,i,j,hx,hy,hd⟩:=read
  let p':Fin (pages a r b):=(page a r b).symm (reversePage (page a r b p))
  have pg:reversePage (page a r b p')=page a r b p:=by
    rw [show page a r b p'=reversePage (page a r b p) from Equiv.apply_symm_apply ..];rfl
  refine ⟨p',i.rev,j.rev,?_,?_,?_⟩
  · change e (reversePage (page a r b p'),i.rev.rev)=x
    rw [pg,Fin.rev_rev];exact hx
  · change N.right (e (reversePage (page a r b p'),j.rev.rev))=y
    rw [pg,Fin.rev_rev];exact hy
  · rw [prev_node] at hd;rw [plus_node ha]
    change -1=(j.val:ℤ)-(i.val:ℤ) at hd
    change 1=(j.rev.val:ℤ)-(i.rev.val:ℤ)
    have hi:=i.isLt;have hj:=j.isLt
    change i.val<2^a at hi;change j.val<2^a at hj
    change 1=((2^a-(j.val+1):ℕ):ℤ)-((2^a-(i.val+1):ℕ):ℤ)
    omega

#print axioms reverse_cell
#print axioms reverse_reads

end Paper7.ExposureSeats
