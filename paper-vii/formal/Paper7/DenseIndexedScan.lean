import Paper7.DenseMarginalAddresses
import Paper7.FinitePrecisionBinaryPanel

/-! A sequential histogram scan visits every supplied table word once per
numbered port. Its input cursor advances in physical radix order. Entries
for all labels share this one pass, including empty arity and unit alphabets. -/
noncomputable section
namespace Paper7.DenseIndexed
open DenseMarginalFile ProductContraction FinitePrecision
open scoped BigOperators

variable {q d r : ℕ}

abbrev Cell (q d : ℕ) (i : Fin d) := (Fin (high q i)×Fin q)×Fin (low q i)
def cells (q d : ℕ) (i : Fin d) : List (Cell q d i) :=
  (List.finRange (q^d)).map (layout q i).symm

theorem physical_order (q d : ℕ) (i : Fin d) : (cells q d i).map (layout q i)=List.finRange (q^d) := by
  simp only [cells,List.map_map,Equiv.self_comp_symm,List.map_id]

theorem lex_position (i : Fin d) (c : Cell q d i) : (layout q i c).val=(c.1.1.val*q+c.1.2.val)*low q i+c.2.val := by
  change c.2.val+low q i*(c.1.2.val+q*c.1.1.val)=_
  ring

def push (T : Fin (q^d)→Word r) (i : Fin d) (h : Fin q→Word r) (c : Cell q d i) :=
  Function.update h c.1.2 (h c.1.2+T (layout q i c))

def hist (T : Fin (q^d)→Word r) (i : Fin d) : Fin q→Word r := (cells q d i).foldl (push T i) (fun _=>0)

theorem accumulation (T : Fin (q^d)→Word r) (i : Fin d) (a : Fin q) (rows : List (Cell q d i)) (h : Fin q→Word r) :
    rows.foldl (push T i) h a=h a+(rows.map (fun c=>if c.1.2=a then T (layout q i c) else 0)).sum := by
  induction rows generalizing h with
  | nil=>simp
  | cons c cs ih=>
    rw [List.foldl_cons,ih,List.map_cons,List.sum_cons]
    by_cases yes:c.1.2=a
    · subst a;simp [push,add_assoc]
    · simp [push,yes,Ne.symm yes]

theorem correct (T : (Fin d→Fin q)→Word r) (i : Fin d) (a : Fin q) :
    hist (T ∘ finFunctionFinEquiv.symm) i a=marginal T i a := by
  rw [hist,accumulation,zero_add]
  let row := fun c : Cell q d i=>if c.1.2=a then T (finFunctionFinEquiv.symm (layout q i c)) else 0
  have total : ((cells q d i).map row).sum=∑c,row c := by
    unfold cells;rw [List.map_map,←List.ofFn_eq_map,Fin.sum_ofFn]
    exact (layout q i).symm.sum_comp row
  change ((cells q d i).map row).sum=_
  rw [total,marginal,←finFunctionFinEquiv.symm.sum_comp,←(layout q i).sum_comp]
  apply Finset.sum_congr rfl;intro c _
  obtain ⟨⟨u,h⟩,l⟩:=c
  simp only [row,selected]

theorem width_q (i : Fin d) : (cells q d i).length=q^d := by simp [cells]

/-- Count the two sequential table passes intrinsic to the implementation:
a single pass for the total, and one pass for each port histogram. -/
def reads (q d : ℕ) := q^d+∑i : Fin d,(cells q d i).length
theorem read_count (q d : ℕ) : reads q d=(d+1)*q^d := by simp [reads,width_q,Nat.add_mul,Nat.add_comm]

/-- The actual primitive binary subcircuits used by each word instruction.
Only the two already-read word registers are inputs to this gate block. -/
theorem instruction (op : WordSimulation.RingOp) (w : ℕ) (a b : ℤ) :
    let c := op.block (Sum.inl : Fin w→Fin w⊕Fin w) Sum.inr
    c.gates≤30*(w+1)^2 ∧ c.run (Sum.elim (BinaryPanel.enc w a) (BinaryPanel.enc w b))=BinaryPanel.enc w (BinaryPanel.arithmetic op a b) := by
  constructor
  · exact BinaryPanel.word_cost op Sum.inl Sum.inr
  · have h:=BinaryPanel.bind_run op (WordSimulation.Block.wire (Sum.inl : Fin w→Fin w⊕Fin w)) (WordSimulation.Block.wire Sum.inr)
      (Sum.elim (BinaryPanel.enc w a) (BinaryPanel.enc w b)) (a:=a) (b:=b) rfl rfl
    exact h

end Paper7.DenseIndexed
#print axioms Paper7.DenseIndexed.physical_order
#print axioms Paper7.DenseIndexed.correct
#print axioms Paper7.DenseIndexed.instruction
