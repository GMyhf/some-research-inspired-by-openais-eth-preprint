import Paper7.NormalBarrierSparseWalshCITapeMomentNormalize

/-! A short signed vector is the concatenation of its fixed-width
two's-complement slots. One nonnegative shifted digit per distinct slot
adds to exactly that binary vector, with no carry between slots. -/
noncomputable section
namespace Paper7.NormalBarrier.SparseWalshCI.VectorDigits
open NativeDfsControl.Files NativeBinary MainUniform

def digit (w:ℕ) (z:ℤ):=(z:FinitePrecision.Word w).val
def piece (w i:ℕ) (z:ℤ):ℕ:=2^(i*w)*digit w z
def pack (w:ℕ) {m:ℕ} (z:Fin m→ℤ):ℕ:=∑i:Fin m,piece w i.val (z i)
def data_ (w:ℕ) {m:ℕ} (z:Fin m→ℤ):=(List.ofFn (fun i=>SignedGroup.word w (z i))).flatten

theorem as_bank (w:ℕ) {m:ℕ} (z:Fin m→ℤ):data_ w z=Words.bank w m (Words.expansion z) := by
  rw [data_,Words.bank,NativeMoment.blocks,←List.map_coe_finRange,List.flatMap_map,List.ofFn_eq_map,←List.flatMap_def]
  apply List.flatMap_congr;intro i _;rw [Words.expanded];rfl
theorem next_ (w m:ℕ) (z:Fin (m+1)→ℤ):
    pack w z=digit w (z 0)+2^w*pack w (z∘Fin.succ) := by
  rw [pack,Fin.sum_univ_succ];simp only [piece,Fin.val_zero,Nat.zero_mul,pow_zero,one_mul,Fin.val_succ,
    Nat.add_mul,one_mul,pow_add,pack,Finset.mul_sum,Function.comp_apply]
  apply congrArg (_+·);apply Finset.sum_congr rfl;intro i _;ring

theorem encode_pack (w:ℕ) {m:ℕ} (z:Fin m→ℤ):SignedGroup.word (m*w) (pack w z:ℤ)=data_ w z := by
  simp only [SignedGroup.word,Int.cast_natCast,encode_cast]
  induction m with
  | zero=>simp [data_,BitStream.low]
  | succ n ih=>
    let a:=digit w (z 0);let b:=pack w (z∘Fin.succ)
    have bound:a<2^w:=ZMod.val_lt _
    have form:pack w z=2^w*b+a:=by rw [next_,Nat.add_comm]
    have low:pack w z%2^w=a:=by rw [form,Nat.mul_add_mod,Nat.mod_eq_of_lt bound]
    have high:pack w z/2^w=b:=by rw [form,Nat.mul_add_div (Nat.two_pow_pos _),Nat.div_eq_of_lt bound,Nat.add_zero]
    rw [show (n+1)*w=w+n*w by rw [Nat.add_mul,one_mul,Nat.add_comm],NativeBinaryGeometrySplit.low_split,high,ih (z∘Fin.succ)]
    rw [←NativeBinary.low_mod w (pack w z),low]
    change BitStream.low w a []++data_ w (z∘Fin.succ)=(List.ofFn _).flatten
    rw [List.ofFn_succ,List.flatten_cons];rfl

theorem one (w:ℕ) {n:ℕ} (j:Fin n) (z:ℤ):pack w (fun i=>if i=j then z else 0)=piece w j.val z := by
  rw [pack,Finset.sum_eq_single j]
  · simp
  · intro k _ ne;simp [ne,piece,digit]
  · simp

end Paper7.NormalBarrier.SparseWalshCI.VectorDigits
#print axioms Paper7.NormalBarrier.SparseWalshCI.VectorDigits.encode_pack

