import Paper7.DNNFOriginalBitChild

/-! Dynamic addressing on nice rows. The physical generator locates the
named child from its raw node address and matches every digit of its
computed state before emitting each bit of the proper predecessor number. -/
namespace Paper7.DNNF.OrdinaryFile.Writer
open WordSimulation BitStream

def valueBits {w : ℕ} (i : Fin (2^w)) (j : Fin w) := i.val.testBit j.val

theorem valueBits_inj (w : ℕ) : Function.Injective (valueBits (w := w)) := by
  intro x y eq
  have E : BitVec.ofFin x = BitVec.ofFin y := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact congrFun eq ⟨j,hj⟩
  exact congrArg BitVec.toFin E

def finiteLookup {I : Type} (w : ℕ) (bits : Fin w→I) (f : Fin (2^w)→Bool) : Block I Unit :=
  anyG (fun u => if f u then pattern w bits (valueBits u) else .constant false) (List.finRange (2^w))

theorem finiteLookup_value {I : Type} (w : ℕ) (bits : Fin w→I) (f : Fin (2^w)→Bool)
    (v : I→Bool) (x : Fin (2^w)) (encoded : v ∘ bits = valueBits x) :
    (finiteLookup w bits f).run v () = f x := by
  apply Bool.eq_iff_iff.mpr
  simp only [finiteLookup,anyG_run,List.any_eq_true,List.mem_finRange,true_and]
  constructor
  · rintro ⟨u,hu⟩
    split at hu
    next yes =>
      rw [pattern_run,decide_eq_true_eq] at hu
      exact (valueBits_inj w (encoded.symm.trans (funext hu))).symm ▸ yes
    · exact Bool.noConfusion hu
  · intro yes
    exact ⟨x,by simp [yes,pattern_run]; exact congrFun encoded⟩

theorem finiteLookup_cost {I : Type} (w : ℕ) (bits : Fin w→I) (f : Fin (2^w)→Bool) :
    (finiteLookup w bits f).gates ≤ 2^w*(w+2)+1 := by
  apply (anyG_bound _ _ (w+1) ?_).trans
  · simp
  · intro u
    by_cases yes : f u <;> simp [yes,pattern_cost,Block.gates]

def selectNode {I : Type} (N : ℕ) (p : Fin (addressWidth N)→I) (f : Fin N→Block I Unit) : Block I Unit :=
  anyG (fun i => Block.combine (· && ·) (pattern _ p (addressBits i)) (f i)) (List.finRange N)

theorem selectNode_value {I : Type} (N : ℕ) (p : Fin (addressWidth N)→I) (f : Fin N→Block I Unit)
    (v : I→Bool) (i : Fin N) (encoded : v ∘ p = addressBits i) :
    (selectNode N p f).run v () = (f i).run v () := by
  apply Bool.eq_iff_iff.mpr
  simp only [selectNode,anyG_run,List.any_eq_true,List.mem_finRange,true_and,Block.run_combine,
    Bool.and_eq_true,pattern_run,decide_eq_true_eq]
  constructor
  · rintro ⟨j,match_,true_⟩
    exact (addressBits_inj N (encoded.symm.trans (funext match_))).symm ▸ true_
  · intro yes
    exact ⟨i,congrFun encoded,yes⟩

theorem selectNode_cost {I : Type} (N : ℕ) (p : Fin (addressWidth N)→I) (f : Fin N→Block I Unit)
    (P : ℕ) (h : ∀ i,(f i).gates≤P) : (selectNode N p f).gates ≤ N*(addressWidth N+P+3)+1 := by
  apply (anyG_bound _ _ (addressWidth N+P+2) ?_).trans
  · simp
  · intro i
    simp [pattern_cost]
    have := h i
    omega

def childWord {a N w : ℕ} (i t : Fin N) (k : Fin (2^w)) (b : Bool) : Block (NicePin a N w) (Fin w) :=
  Block.vector w (fun h => childDigit i t k h b)

def addressBit {N w : ℕ} (i : Fin N) (k : Fin (2^w)) (p : Part) (j : ℕ) :=
  ((addrCode N w) (entry i k p)).val.testBit j

def pointer {a N w : ℕ} (i : Fin N) (k : Fin (2^w)) (side b : Bool) (j : ℕ) :
    Block (NicePin a N w) Unit :=
  selectNode N (.child i side) (fun t => Block.seq (childWord i t k b)
    (finiteLookup w id (fun u => addressBit t u .result j)))

def pointerPrice (a N w : ℕ) := N*(addressWidth N+(w*(w*(2*a+3)+2)+(2^w*(w+2)+1))+3)+1

theorem pointer_cost {a N w : ℕ} (i : Fin N) (k : Fin (2^w)) (side b : Bool) (j : ℕ) :
    (pointer (a := a) i k side b j).gates ≤ pointerPrice a N w := by
  apply selectNode_cost
  intro t
  change (childWord i t k b).gates + (finiteLookup w id (fun u => addressBit t u .result j)).gates ≤ _
  apply Nat.add_le_add _ (finiteLookup_cost ..)
  simp only [childWord,Block.gates_vector]
  calc
    _ ≤ ∑ _h : Fin w, (w*(2*a+3)+2) := Finset.sum_le_sum (fun h _ => childDigit_cost (a := a) i t k h b)
    _ = _ := by simp

theorem pointer_value {V : Type} [DecidableEq V] {m N w : ℕ} (e : V ≃ Fin m) (T : Nice V N)
    (hw : ∀ i,(T.bag i).card≤w) (i : Fin N) (k : Fin (2^w)) (side b : Bool) (j : ℕ) (t : Fin N)
    (target : stepChild (i := i) (T.step i) side = some t) :
    (pointer i k side b j).run (nicePins e T hw) () =
      addressBit t (T.rowCode hw t (T.childRow i t (T.decode hw i k) b)) .result j := by
  unfold pointer
  rw [selectNode_value _ _ _ _ t (by funext u; simp [nicePins,target])]
  apply finiteLookup_value
  funext h
  exact (Block.run_vector ..).trans (childDigit_value e T hw i t k h b)

end Paper7.DNNF.OrdinaryFile.Writer
#print axioms Paper7.DNNF.OrdinaryFile.Writer.pointer_value
#print axioms Paper7.DNNF.OrdinaryFile.Writer.pointer_cost
