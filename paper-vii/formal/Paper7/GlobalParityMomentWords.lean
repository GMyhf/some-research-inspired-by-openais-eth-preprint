import Paper7.GlobalParityRawSamples
import Paper7.NativeBinaryIntegerCodec

/-! The private witness itself is the low part of a deterministic tower
word. The ordinary blank tail supplies its missing coordinates; the
zero exponent, including on the zero word, has the field value one. -/
noncomputable section
namespace Paper7.GlobalParityMoment
open GlobalParityBinaryTower GlobalParityTowerWords GlobalParityTowerPower GlobalParityRawSamples
open GlobalParityFieldArithmetic QuadraticVerifier.RankReduction.Tape NativeBinary
open scoped Classical
def element (i:ℕ) (w:List Bool):(tower i).K:=
  (tower i).coords.symm ((rawWord i).symm (fun j=>memory w j.val))
def mask (i:ℕ) (j:Fin (width i)):Word i:=Pi.single j 1
theorem coordinate (i:ℕ) (j:Fin (width i)) (x:(tower i).K):dual i (mask i j) x=(tower i).coords x j:=by
  rw [GlobalParityTowerPower.sum_];simp [mask,Pi.single_apply]
theorem representation (i:ℕ) (w:List Bool):inputWord i (element i w)=List.ofFn (fun j:Fin (width i)=>memory w j.val):=by
  unfold inputWord element;rw [LinearEquiv.apply_symm_apply]
  exact congrArg List.ofFn ((rawWord i).apply_symm_apply _)
theorem embedded (i:ℕ) (n:ℕ) (room:n≤width i):Function.Injective (fun x:Fin n→Bool=>element i (List.ofFn x)):=by
  intro x y eq;have words:=congrArg (inputWord i) eq
  rw [representation,representation,List.ofFn_inj] at words
  funext j
  have at_:=congrFun words (Fin.castLE room j)
  change memory (List.ofFn x) j.val=memory (List.ofFn y) j.val at at_
  simpa only [memory_at (List.ofFn x) ⟨j.val,by simp⟩,
    memory_at (List.ofFn y) ⟨j.val,by simp⟩,List.get_eq_getElem,List.getElem_ofFn] using at_
theorem attached (i:ℕ) (pre w:List Bool):Holds i pre.length (memory (pre++w)) (element i w):=by
  unfold Holds;rw [view_ofFn,representation];congr 1;funext j;exact suffix_memory pre w j.val
theorem mask_word (i:ℕ) (a:Fin (width i)):dualBits (mask i a)=List.ofFn (fun j:Fin (width i)=>decide (a=j)):=by
  unfold dualBits;congr 1;funext j;by_cases h:a=j
  · subst j;simp [mask,bit]
  · simp [mask,h,bit]
theorem binary_exponent (j:ℕ):exponent (NativeJetBinaryPower.binary j).reverse=j:=by
  simp only [NativeJetBinaryPower.binary,List.reverse_reverse]
  induction j using Nat.binaryRec' with
  | zero=>simp [exponent]
  | bit b n valid ih=>
    rw [Nat.bits_append_bit n b valid];simp only [exponent,ih];cases b with
    | false=>simp [Nat.bit]
    | true=>simp [Nat.bit];omega
#print axioms attached
#print axioms embedded
#print axioms binary_exponent
end Paper7.GlobalParityMoment
end
