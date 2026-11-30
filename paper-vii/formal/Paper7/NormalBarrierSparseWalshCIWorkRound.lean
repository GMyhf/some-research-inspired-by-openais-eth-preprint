import Paper7.NormalBarrierSparseWalshCIWorkCandidate
import Paper7.NormalBarrierSparseWalshCIWorkSelect

/-! The counted deterministic round measures its current state once,
scores the actual candidate for each public seed, and prunes the
winner. Apart from the bin loops, all frequency scans are sparse. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Trie Storage Decoding
open scoped BigOperators

def trial (h : Fin q→X w→Job (X b)) (A R : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) : Job ℤ :=
  let c:=candidateJob h R t k J m
  let p:=packed h c.1
  let s:=scoreJob (minus A p)
  (s.1,c.2+total p+s.2+1)

def roundJob (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (m : Trie.Tree w) :=
  let prev:=packed h m
  let R:=minus A prev
  let win:=best (fun t=>trial h A R t k (J+b+3) m) base (seeds q)
  let chosen:=candidateJob h R win.1.1 k (J+b+3) m
  let trim:=pruneJob chosen.1 k
  (trim.1,total prev+win.2+chosen.2+trim.2+q+1)

theorem content_residual (A : Bank q w b) (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) :
    content (minus A (packed h m))=Decoder.residual (content A) (fun t i=>(h t i).1) m := by
  rw [minus_read,packed_data,Decoder.residual,Decoder.packed_exact]

theorem trial_value (h : Fin q→X w→Job (X b)) (A R : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :
    (trial h A R t k J m).1=scoreRead (Decoder.residual (content A) (fun t i=>(h t i).1)
      (Decoder.candidate (fun t i=>(h t i).1) (content R) t k m)) := by
  unfold trial;rw [score_value]
  change scoreRead (content (minus A (packed h (candidateJob h R t k J m).1)))=_
  rw [content_residual,candidate_value]

theorem round_value (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (m : Trie.Tree w) :
    (roundJob h A k J base m).1=Decoder.round (content A) (fun t i=>(h t i).1) k base m := by
  simp only [roundJob,prune_returns,candidate_value,best_returns,trial_value,content_residual,Decoder.round]

def packCap (q w b H size allocated : ℕ) :=
  q*((w+1)*(2+size*(H+(w+2)+b+2)+allocated+2*w*size))

theorem pack_bound (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) (H size allocated : ℕ)
    (hc : ∀t i,(h t i).2≤H) (l : (keys m).length≤size) (n : nodes m≤allocated) :
    total (packed h m)≤packCap q w b H size allocated := by
  apply (packed_work h m H hc).trans;unfold packCap;gcongr

theorem candidate_shape (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w)
    (l : (keys m).length≤k) (n : nodes m≤1+2*w*k) :
    (keys (candidateJob h A t k J m).1).length≤3*k ∧ nodes (candidateJob h A t k J m).1≤1+2*w*(3*k) := by
  rw [candidate_value]
  let T:=Decoder.chosenBins (content A) t k
  have short:T.length≤2*k:=by unfold T Decoder.chosenBins;rw [List.length_take];exact min_le_left ..
  unfold Decoder.candidate
  have len:=length_many (readGuess (content A) t) (fun j=>if (h t (readGuess (content A) t j)).1=j then content A t none j else 0) m T
  have amount_:=many_nodes (readGuess (content A) t) (fun j=>if (h t (readGuess (content A) t j)).1=j then content A t none j else 0) m T
  have scaled:=Nat.mul_le_mul_left (2*w) short
  exact ⟨len.trans (by omega),amount_.trans (by nlinarith only [scaled,n])⟩

def trialCap (q w b k H J : ℕ) :=
  candidateCap w b H (J+b+3)+packCap q w b H (3*k) (1+2*w*(3*k))+scoreCap q b (J+b+3)+1

theorem trial_price (h : Fin q→X w→Job (X b)) (A R : Bank q w b) (t : Fin q) (k J H : ℕ) (m : Trie.Tree w)
    (hc : ∀t i,(h t i).2≤H) (ac : ∀t f j,(A t f j).2≤J) (rc : ∀t f j,(R t f j).2≤J+b+3)
    (l : (keys m).length≤k) (n : nodes m≤1+2*w*k) : (trial h A R t k (J+b+3) m).2≤trialCap q w b k H J := by
  let c:=candidateJob h R t k (J+b+3) m
  have sz:=candidate_shape h R t k (J+b+3) m l n
  have p:=pack_bound h c.1 H _ _ hc sz.1 sz.2
  have score_:=score_price (minus A (packed h c.1)) _ (minus_price A _ J ac)
  have cm:=candidate_price h R t k (J+b+3) H m rc hc
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add cm p) score_) 1

def roundCap (q w b k H J : ℕ) :=
  packCap q w b H k (1+2*w*k)+(q+1)*(trialCap q w b k H J+1)+candidateCap w b H (J+b+3)+
    pruneCap w (3*k) (1+2*w*(3*k))+q+1

theorem round_price (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J H : ℕ) (base : Fin q) (m : Trie.Tree w)
    (hc : ∀t i,(h t i).2≤H) (ac : ∀t f j,(A t f j).2≤J) (l : (keys m).length≤k) (n : nodes m≤1+2*w*k) :
    (roundJob h A k J base m).2≤roundCap q w b k H J := by
  let prev:=packed h m
  let R:=minus A prev
  let ev:=fun t=>trial h A R t k (J+b+3) m
  let win:=best ev base (seeds q)
  let c:=candidateJob h R win.1.1 k (J+b+3) m
  have rc:=minus_price A prev J ac
  have old:=pack_bound h m H _ _ hc l n
  have best_:=best_price ev base (seeds q) _ (fun t=>trial_price h A R t k J H m hc ac rc l n)
  rw [show (seeds q).length=q from List.length_ofFn] at best_
  have candidate_:=candidate_price h R win.1.1 k (J+b+3) H m rc hc
  have shape:=candidate_shape h R win.1.1 k (J+b+3) m l n
  have pr : (pruneJob c.1 k).2≤pruneCap w (3*k) (1+2*w*(3*k)) := by
    apply (prune_price c.1 k).trans;unfold pruneCap;gcongr <;> first | exact shape.1 | exact shape.2
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add old best_) candidate_) pr) q) 1

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.round_value
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.round_price
