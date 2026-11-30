import Paper7.NormalBarrierSparseWalshCIWorkRound
import Paper7.NormalBarrierSparseWalshCIIterations

/-! Every public iteration carries its real output and work counter.
A pruned trie has at most k leaves and 1+2wk allocated nodes, at
every iteration, directly from the construction. -/
namespace Paper7.NormalBarrier.SparseWalshCI.Work
open QuadraticVerifier Trie Storage Decoding

def iterations (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) : ℕ→Job (Trie.Tree w)
  | 0=>(.empty,1)
  | j+1=>
    let c:=iterations h A k J base j
    let next:=roundJob h A k J base c.1
    (next.1,c.2+next.2+1)

theorem iterations_value (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (n : ℕ) :
    (iterations h A k J base n).1=Decoder.iterate (content A) (fun t i=>(h t i).1) k base n := by
  induction n with | zero=>rfl | succ n ih=>simp only [iterations,round_value,ih,Decoder.iterate]

theorem state_size (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J : ℕ) (base : Fin q) (n : ℕ) :
    (keys (iterations h A k J base n).1).length≤k ∧ nodes (iterations h A k J base n).1≤1+2*w*k := by
  refine ⟨(congrArg (fun a=>(keys a).length) (iterations_value ..)).le.trans (Decoder.iterate_size ..),?_⟩
  cases n with
  | zero=>simp [iterations,nodes]
  | succ n=>
    rw [iterations_value,Decoder.iterate,Decoder.round]
    exact prune_nodes ..

theorem iterations_price (h : Fin q→X w→Job (X b)) (A : Bank q w b) (k J H : ℕ) (base : Fin q)
    (hc : ∀t i,(h t i).2≤H) (ac : ∀t f j,(A t f j).2≤J) (n : ℕ) :
    (iterations h A k J base n).2≤1+n*(roundCap q w b k H J+1) := by
  induction n with
  | zero=>simp [iterations]
  | succ n ih=>
    let v:=iterations h A k J base n
    have sz:=state_size h A k J base n
    have price:=round_price h A k J H base v.1 hc ac sz.1 sz.2
    change v.2+(roundJob h A k J base v.1).2+1≤_
    change v.2≤_ at ih
    rw [Nat.add_mul,Nat.one_mul];omega

end Paper7.NormalBarrier.SparseWalshCI.Work
#print axioms Paper7.NormalBarrier.SparseWalshCI.Work.iterations_price
