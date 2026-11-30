import Paper7.FinitePrecisionBinaryPanel
import Paper7.FinitePrecisionIntegerCircuit

/-! Executable full-word zero tests and zero-to-one replacement.  The public
false and true rails are explicit inputs here and are emitted once by the
whole evaluator.  No test of an unexamined word is a free primitive. -/

namespace Paper7.SparseWordPorts

open WordSimulation BinaryPanel

variable {E : Type} {W : ℕ}

abbrev Input (E : Type) (W : ℕ) := E × Fin W
abbrev Rails (E : Type) (W : ℕ) := Input E W ⊕ Bool

def feed (x : Input E W → Bool) : Rails E W → Bool := Sum.elim x id

def value (x : Input E W → Bool) (e : E) : ℕ := (bitWord (fun j => x (e,j))).toNat

theorem bits_value (x : Input E W → Bool) (e : E) :
    enc W (value x e)=fun j => x (e,j) := by
  have h : BitVec.ofNat W (value x e)=bitWord (fun j => x (e,j)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat,value]
    exact Nat.mod_eq_of_lt (bitWord (fun j => x (e,j))).isLt
  simp only [enc,BitVec.ofInt_natCast,h,bits_bitWord]

theorem zero_iff (x : Input E W → Bool) (e : E) :
    (∀ j,x (e,j)=false) ↔ value x e=0 := by
  constructor
  · intro h
    have hb : bitWord (fun j => x (e,j))=0#W := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [bitWord_digit _ (⟨i,hi⟩ : Fin W),h,BitVec.getLsbD_zero]
    simp only [value,hb,BitVec.toNat_zero]
  · intro h j
    have hb : bitWord (fun j => x (e,j))=0#W := BitVec.eq_of_toNat_eq (by simpa [value] using h)
    have ht := congrArg (fun b : BitVec W => b.getLsbD j) hb
    simpa only [bitWord_digit,BitVec.getLsbD_zero] using ht

def nonzero (e : E) : Block (Rails E W) Unit :=
  .seq (Block.equal W (fun j => .inl (e,j)) (fun _ => .inr false))
    (.binary (fun a _ => !a) () ())

theorem nonzero_run (x : Input E W → Bool) (e : E) :
    (nonzero e).run (feed x) ()=decide (value x e≠0) := by
  simp only [nonzero,Block.run,Block.run_equal,feed,Sum.elim_inl,Sum.elim_inr,id_eq]
  simp [zero_iff]

theorem nonzero_cost (e : E) : (nonzero (W:=W) e).gates=2*W+2 := by
  simp [nonzero,Block.gates]

def masked (e : E) : Code (Rails E W) W :=
  .seq (Block.retain (nonzero e))
    (Block.muxVector (.inr ()) (fun j => .inl (.inl (e,j)))
      (fun j => .inl (.inr (enc W 1 j))))

theorem masked_run (x : Input E W → Bool) (e : E) :
    (masked e).run (feed x)=enc W (if value x e=0 then 1 else value x e) := by
  funext j
  change (Block.muxVector (.inr ()) (fun j => .inl (.inl (e,j)))
    (fun j => .inl (.inr (enc W 1 j)))).run
      (Sum.elim (feed x) ((nonzero e).run (feed x))) j=_
  rw [Block.run_muxVector]
  change (if (nonzero e).run (feed x) () then x (e,j) else enc W 1 j)=_
  rw [nonzero_run]
  by_cases h : value x e=0
  · simp [h]
  · simpa [h] using (congrFun (bits_value x e) j).symm

theorem masked_cost (e : E) : (masked (W:=W) e).gates=5*W+2 := by
  simp only [masked,Block.gates,Block.gates_retain,nonzero_cost,Block.gates_muxVector]
  omega

#print axioms bits_value
#print axioms nonzero_run
#print axioms masked_run
#print axioms masked_cost

end Paper7.SparseWordPorts
