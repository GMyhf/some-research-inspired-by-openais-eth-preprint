import Paper7.DNNFOriginalPublicRawPackets

/-! Raw bits are installed in initially blank evaluator memory by one
charged constant row for each original position. -/
namespace Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
open WordSimulation WordSimulation.MultiTape Interpreter

def seeds (base : ℕ) : List Bool→List Row
  | []=>[] | b::bs=>Flat.constantRow base b::seeds (base+1) bs

theorem seeds_length (base : ℕ) (xs : List Bool) : (seeds base xs).length=xs.length:=by
  induction xs generalizing base with | nil=>rfl | cons b bs ih=>simp [seeds,ih]

theorem seeds_inside (base : ℕ) (xs : List Bool) : Flat.Inside (base+xs.length) (seeds base xs):=by
  induction xs generalizing base with
  | nil=>simp [Flat.Inside,seeds]
  | cons b bs ih=>
    intro r mem
    rcases List.mem_cons.mp mem with rfl|more
    · simp [Flat.constantRow]
    · simpa only [List.length_cons,show base+1+bs.length=base+(bs.length+1) from by omega] using ih (base+1) r more

theorem seed_paste (base : ℕ) (xs : List Bool) (mem : ℤ→Bool) : rows 0 mem (seeds base xs)=paste base mem xs:=by
  induction xs generalizing base mem with
  | nil=>rfl
  | cons b bs ih=>
    have writing : writeRow 0 mem (Flat.constantRow base b)=Function.update mem (base:ℤ) b:=by
      simp only [writeRow,Flat.constantRow,zero_add,Nat.cast_zero,Flat.mask_value]
    simp only [seeds,rows,writing,ih,paste,Nat.cast_add,Nat.cast_one]

theorem paste_after (pos : ℤ) (xs : List Bool) (mem : ℤ→Bool) (z : ℤ) (hi : pos+xs.length≤z) :
    paste pos mem xs z=mem z:=by
  induction xs generalizing pos mem with
  | nil=>rfl
  | cons b bs ih=>
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one] at hi
    rw [paste,ih (pos+1) (Function.update mem pos b) (by omega),Function.update_of_ne (by omega)]

theorem seed_input (xs : List Bool) : rows 0 (fun _=>false) (seeds 0 xs)=input xs:=by
  rw [seed_paste];funext z
  by_cases inside_ : 0≤z ∧ z.toNat<xs.length
  · let i : Fin xs.length:=⟨z.toNat,inside_.2⟩
    have at_ : (0:ℤ)+(i.val:ℤ)=z:=by simp [i,Int.toNat_of_nonneg inside_.1]
    have found:=paste_at (0:ℤ) (fun _=>false) xs i
    rw [at_] at found
    simpa only [input,Flat.external,dif_pos inside_] using found
  · have zero_ : paste 0 (fun _=>false) xs z=false:=by
      by_cases neg : z<0
      · exact paste_before 0 (fun _=>false) xs z neg
      · exact paste_after 0 xs (fun _=>false) z (by omega)
    simpa only [Nat.cast_zero,input,Flat.external,dif_neg inside_] using zero_

end Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw
#print axioms Paper7.DNNF.OrdinaryTree.SparseOrder.SourceTape.BagSource.Raw.seed_input
