import Paper7.NormalBarrierSparseWalshCIWork
import Paper7.NormalBarrierSparseWalshCISortCost
import Paper7.NormalBarrierSparseWalshCIDecoder

/-! Executed and charged top-bin selection, bit comparisons, hash-back
tests, and sparse writes for one proposed frequency update. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Trie Storage Decoding Finset
open scoped BigOperators

abbrev Bank (q w b : ℕ) := Fin q→Option (Fin w)→X b→Job ℤ
def content (A : Bank q w b) : Decoding.Data (Fin q) (X b) w := fun t f j=>(A t f j).1

def minus (A : Bank q w b) (p : Store q w (Job (Trie.Tree b))) : Bank q w b :=
  fun t f j=>
    let x:=A t f j
    let y:=countedRead b (access p t f).1 j
    (x.1-y.1,x.2+y.2+2)

theorem minus_read (A : Bank q w b) (p : Store q w (Job (Trie.Tree b))) :
    content (minus A p)=bankSub (content A) (data_ p) := by
  funext t f j;simp [content,minus,read_price,data_,bankSub]

theorem minus_price (A : Bank q w b) (p : Store q w (Job (Trie.Tree b))) (J : ℕ)
    (ac : ∀t f j,(A t f j).2≤J) (t : Fin q) (f : Option (Fin w)) (j : X b) :
    (minus A p t f j).2≤J+b+3 := by simp [minus,read_price];have z:=ac t f j;omega

def guessJob (A : Bank q w b) (t : Fin q) (j : X b) : Job (X w) :=
  let y:=A t none j
  let bits:=Vector.ofFn fun i:Fin w=>A t (some i) j
  let v:=search y.1 (fun i=>(bits[i.val]'i.isLt).1)
  (QuotientRecovery.BinaryBasis.entry (QuotientRecovery.BinaryBasis.packed v),y.2+1+∑i:Fin w,((bits[i.val]'i.isLt).2+4))

theorem guess_value (A : Bank q w b) (t : Fin q) (j : X b) : (guessJob A t j).1=readGuess (content A) t j := by
  funext i
  simp [guessJob,readGuess,content,QuotientRecovery.BinaryBasis.entry_packed]

def guessCap (w J : ℕ) := J+1+w*(J+4)

theorem guess_price (A : Bank q w b) (J : ℕ) (ac : ∀t f j,(A t f j).2≤J) (t : Fin q) (j : X b) :
    (guessJob A t j).2≤guessCap w J := by
  simp only [guessJob,Vector.getElem_ofFn,guessCap]
  have pts:=sum_le_sum (s:=univ) (fun i _=>Nat.add_le_add_right (ac t (some i) j) 4)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at pts
  exact Nat.add_le_add (Nat.add_le_add_right (ac t none j) 1) pts

def topJob (A : Bank q w b) (t : Fin q) (k J : ℕ) : Job (List (X b)) :=
  let s:=SortCost.sort (fun i j=>decide ((A t none j).1.natAbs≤(A t none i).1.natAbs)) b (addresses b)
  let xs:=s.1.take (2*k)
  (xs,s.2*(2*J+4)+(b+2)*2^b+xs.length+1)

def topCap (b J : ℕ) := ((6*b+1)*2^b+1)*(2*J+4)+(b+2)*2^b+2^b+1

theorem top_exact (A : Bank q w b) (t : Fin q) (k J : ℕ) :
    (topJob A t k J).1=Decoder.chosenBins (content A) t k ∧
    (topJob A t k J).2≤topCap b J ∧ (topJob A t k J).1.length≤2^b := by
  let cmp:=fun i j=>decide ((A t none j).1.natAbs≤(A t none i).1.natAbs)
  have len:(addresses b).length=2^b:=List.length_ofFn
  obtain ⟨eq,bd⟩:=SortCost.sort_exact cmp b (addresses b) len.le
  rw [len] at bd
  have use:((SortCost.sort cmp b (addresses b)).1.take (2*k)).length≤2^b := by
    rw [eq,List.length_take,(List.mergeSort_perm (addresses b) cmp).length_eq,len];exact min_le_right ..
  have mul_:=Nat.mul_le_mul_right (2*J+4) bd
  exact ⟨congrArg (List.take (2*k)) eq,by exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right mul_ _) use) 1,use⟩

def amount (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (j : X b) : Job ℤ :=
  let u:=guessJob A t j
  let y:=A t none j
  let z:=h t u.1
  (if z.1=j then y.1 else 0,u.2+y.2+z.2+b+2)

def candidateJob (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :=
  let T:=topJob A t k J
  let c:=insert (guessJob A t) (amount h A t) m T.1
  (c.1,c.2+T.2)

theorem candidate_value (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :
    (candidateJob h A t k J m).1=Decoder.candidate (fun t i=>(h t i).1) (content A) t k m := by
  simp only [candidateJob,insert_returns,(top_exact ..).1,guess_value,amount,Decoder.candidate,content]

def candidateCap (w b H J : ℕ) :=
  1+2^b*(guessCap w J+(guessCap w J+J+H+b+2)+w+2)+topCap b J

theorem candidate_price (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J H : ℕ) (m : Trie.Tree w)
    (ac : ∀t f j,(A t f j).2≤J) (hc : ∀t i,(h t i).2≤H) :
    (candidateJob h A t k J m).2≤candidateCap w b H J := by
  let T:=topJob A t k J
  let G:=guessCap w J
  have terms (j : X b) : (amount h A t j).2≤G+J+H+b+2 := by
    have a:=guess_price A J ac t j
    have y:=ac t none j;have z:=hc t (guessJob A t j).1
    unfold amount;change (guessJob A t j).2+_+_+b+2≤_;dsimp [G];omega
  have ci:=insert_work (guessJob A t) (amount h A t) m T.1 G _ (guess_price A J ac t) terms
  have len:=Nat.mul_le_mul_right (G+(G+J+H+b+2)+w+2) (top_exact A t k J).2.2
  have cost: T.2≤topCap b J:=(top_exact ..).2.1
  change T.1.length*_≤_ at len
  change (insert (guessJob A t) (amount h A t) m T.1).2+T.2≤1+2^b*(G+(G+J+H+b+2)+w+2)+topCap b J
  omega

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.candidate_price
