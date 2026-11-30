import Paper7.CircuitLanguageResidueVerdict
import Paper7.WordMultiTapeFormulaIndependent
import Paper7.WordMultiTapeFormulaCuboid
import Paper7.AlgebraPermissionUniversalWitness
import Paper7.NativeBinaryBitwise

/-! Read a big-endian input substring as little-endian operand columns,
including unsigned zero extension. A real uniform row loop writes every
requested destination bit and preserves the complete lower prefix. -/
namespace Paper7.CircuitLanguages.Preparation.ResidueSlices
open NativeBinary WordSimulation.MultiTape CounterCode.Stmt.Emitter Interpreter Flat BooleanTree

def index (k : ℕ):Term (k+1):=.var (Fin.last k)
def ones (x : Term k):=x.plus (.constant 1)
def rawBits (m : ℤ→Bool) (a h : ℕ) (i : Fin h):=m (a+i.val:ℕ)
def number (m : ℤ→Bool) (a h : ℕ):=FiniteThreshold.number (rawBits m a h)
def takeBit (a h i : Term k):Formula k:=
  .branch ((ones i).minus h) (.constant 0) (.bit (a.plus ((h.minus (.constant 1)).minus i))) (.fixed false)
theorem digit (a h i : Term k) (v : Fin k→ℕ) (m : ℤ→Bool) :
    (takeBit a h i).value v m=(number m (a.eval v) (h.eval v)).testBit (i.eval v):=by
  simp only [takeBit,UniformTableau.branch_value,ones,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]
  by_cases low:i.eval v<h.eval v
  · rw [if_pos low,UniformTableau.bit_value]
    let j:Fin (h.eval v):=⟨h.eval v-1-i.eval v,by omega⟩
    have hj:=PermissionUniversalWitness.digit (rawBits m (a.eval v) (h.eval v)) j
    have back : h.eval v-1-j.val=i.eval v:=by dsimp [j];omega
    rw [back] at hj;exact hj
  · rw [if_neg low]
    have small: number m (a.eval v) (h.eval v)<2^(i.eval v):=
      (FiniteThreshold.number_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow small];rfl

theorem digit_safe (a h i : Term k) (v : Fin k→ℕ) (N : ℕ) (fit : a.eval v+h.eval v≤N):
    (takeBit a h i).safe v N:=by
  unfold takeBit Formula.safe Formula.tree
  simp only [ones,Term.minus,Term.plus,Term.eval,Bin.eval,Nat.sub_eq_zero_iff_le,Nat.succ_le_iff]
  split
  · change a.eval v+(h.eval v-1-i.eval v)<N;omega
  · trivial

def paint (n b : Term k) (f : Formula (k+1)):Family k:=
  (Schema.each n (Schema.set (b.up.plus (index k)) f)).compile (b.plus n)
theorem painted (n b : Term k) (f : Formula (k+1)) (v : Fin k→ℕ) (m : ℤ→Bool)
    (safe : ∀i<n.eval v,f.safe (extend v i) (b.eval v)):
    let out:=rows 0 m ((paint n b f).rows v)
    (∀i : Fin (n.eval v),out (b.eval v+i:ℕ)=f.value (extend v i) m) ∧
      ∀i : ℕ,i<b.eval v→ out i=m i:=by
  let c:=Schema.each n (Schema.set (b.up.plus (index k)) f)
  let A:=fun i:ℕ=>(⟨b.eval v+i,f.tree (extend v i)⟩:Assignment)
  have tasks : c.tasks v=(List.range (n.eval v)).map A:=by
    simp only [c,Schema.tasks,Term.plus,Term.eval,Bin.eval,Term.lifted,index,extend,Fin.lastCases_last]
    exact UniformTableau.single_map _ A
  have unique : ((c.tasks v).map Assignment.dst).Nodup:=by
    rw [tasks,List.map_map];apply List.Nodup.map _ List.nodup_range;intro i j e;exact Nat.add_left_cancel e
  have all_ (g : Assignment) (mem : g∈c.tasks v):∃i,i<n.eval v ∧ g=A i:=by
    rw [tasks,List.mem_map] at mem
    obtain ⟨i,limit,rfl⟩:=mem;exact ⟨i,List.mem_range.mp limit,rfl⟩
  have facts:=assignment_batch c v (b.plus n) m (b.eval v) unique
    (fun g mem=>by obtain ⟨i,_,rfl⟩:=all_ g mem;exact Nat.le_add_right _ _)
    (fun g mem=>by obtain ⟨i,hi,rfl⟩:=all_ g mem;intro p q prefix_ _;exact (f.tree _).congr_mem p q _ (safe _ hi) prefix_)
    (fun g mem=>by obtain ⟨i,hi,rfl⟩:=all_ g mem;exact ⟨Nat.add_lt_add_left hi _,(f.tree _).increase (Nat.le_add_right _ _) (safe _ hi)⟩)
  constructor
  · intro i;apply facts.1 (A i);rw [tasks];exact List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  · intro i hi;apply facts.2 i (hi.trans_le (Nat.le_add_right _ _));intro a mem
    obtain ⟨j,_,rfl⟩:=all_ a mem;change i≠b.eval v+j;omega

def word (n a h b : Term k):Family k:=paint n b (takeBit a.up h.up (index k))
theorem loaded (n a h b : Term k) (v : Fin k→ℕ) (m raw : ℤ→Bool) (N : ℕ) (fit : a.eval v+h.eval v≤N)
    (enough : N≤b.eval v) (same : agree N m raw) :
    let out:=rows 0 m ((word n a h b).rows v)
    view out (b.eval v) (n.eval v)=BitStream.low (n.eval v) (number raw (a.eval v) (h.eval v)) [] ∧
      ∀i : ℕ,i<b.eval v→ out i=m i:=by
  have safe (j : ℕ) (_h : j<n.eval v): (takeBit a.up h.up (index k)).safe (extend v j) (b.eval v):=by
    apply digit_safe;simp only [Term.lifted];omega
  obtain ⟨bits,old⟩:=painted n b (takeBit a.up h.up (index k)) v m safe
  refine ⟨(low_at ..).mpr ?_,old⟩;intro i
  have read_:=digit a.up h.up (index k) (extend v i.val) m
  have values : number m (a.eval v) (h.eval v)=number raw (a.eval v) (h.eval v):=by
    apply congrArg FiniteThreshold.number;funext j;apply same;have:=j.isLt;omega
  simp only [Term.lifted,index,Term.eval,extend,Fin.lastCases_last,values] at read_
  exact (bits i).trans read_
end Paper7.CircuitLanguages.Preparation.ResidueSlices
#print axioms Paper7.CircuitLanguages.Preparation.ResidueSlices.loaded

