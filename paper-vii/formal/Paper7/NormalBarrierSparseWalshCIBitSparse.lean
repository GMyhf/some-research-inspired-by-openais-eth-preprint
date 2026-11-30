import Paper7.NormalBarrierSparseWalshCISigned
import Paper7.NormalBarrierSparseWalshCIWorkRound

/-! Binary-register updates on sparse records. Top-bin and frequency
sorts compare magnitudes read by the physical comparison instruction. -/
namespace Paper7.NormalBarrier.SparseWalshCI.BitWork
open QuadraticVerifier Trie Storage Decoding Work
open scoped BigOperators

def addLeaf : (n : ℕ)→Trie.Tree n→X n→ℤ→Job (Trie.Tree n)
  | 0,m,_,z=>(.leaf (Register.plus (base m) z),1)
  | n+1,m,i,z=>
    let p:=kids m
    if i 0=0 then
      let r:=addLeaf n p.1 (i ∘ Fin.succ) z
      (.node r.1 p.2,r.2+1)
    else
      let r:=addLeaf n p.2 (i ∘ Fin.succ) z
      (.node p.1 r.1,r.2+1)

theorem addLeaf_eq (m : Trie.Tree n) (i : X n) (z : ℤ) : addLeaf n m i z=countedAdd n m i z := by
  induction n with
  | zero=>simp only [addLeaf,countedAdd,Register.plus_value]
  | succ n ih=>simp only [addLeaf,countedAdd,ih]

def insert_ {I : Type*} (hash : I→Job (X n)) (val : I→Job ℤ) (m : Trie.Tree n) : List I→Job (Trie.Tree n)
  | []=>(m,1)
  | i::is=>
    let rest:=insert_ hash val m is
    let h:=hash i
    let z:=val i
    let a:=addLeaf n rest.1 h.1 z.1
    (a.1,rest.2+h.2+z.2+a.2+1)

theorem insert_eq {I : Type*} (h : I→Job (X n)) (z : I→Job ℤ) (m : Trie.Tree n) (xs : List I) :
    insert_ h z m xs=Work.insert h z m xs := by induction xs with | nil=>rfl | cons i xs ih=>simp only [insert_,Work.insert,ih,addLeaf_eq]

def compress_ (h : X w→Job (X b)) (f : Option (Fin w)) (m : Trie.Tree w) :=
  let a:=insert_ h (marked f m) .empty (keys m)
  (a.1,a.2+keyWork m)

def tables (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) := fill fun t f=>compress_ (h t) f m
theorem tables_eq (h : Fin q→X w→Job (X b)) (m : Trie.Tree w) : tables h m=Work.packed h m := by
  simp only [tables,Work.packed,compress_,compress,insert_eq]

def residual_ (A : Bank q w b) (p : Store q w (Job (Trie.Tree b))) : Bank q w b :=
  fun t f j=>
    let x:=A t f j
    let y:=countedRead b (access p t f).1 j
    (Register.difference_ x.1 y.1,x.2+y.2+2)
theorem residual_eq (A : Bank q w b) (p : Store q w (Job (Trie.Tree b))) : residual_ A p=minus A p := by
  funext t f i;simp only [residual_,minus,Register.diff_value]

def search_ (x : ℤ) (y : Fin w→ℤ) : X w := fun i=>
  if Register.atMost (Register.abs_ x) (Register.product 2 (Register.abs_ (y i))) then 1 else 0
theorem search_eq (x : ℤ) (y : Fin w→ℤ) : search_ x y=search x y := by
  funext i;simp only [search_,search,Register.at_most,Register.abs_value,Register.prod_value,decide_eq_true_eq]

def guess_ (A : Bank q w b) (t : Fin q) (j : X b) : Job (X w) :=
  let y:=A t none j
  let bits:=Vector.ofFn fun i:Fin w=>A t (some i) j
  let v:=search_ y.1 (fun i=>(bits[i.val]'i.isLt).1)
  (QuotientRecovery.BinaryBasis.entry (QuotientRecovery.BinaryBasis.packed v),y.2+1+∑i:Fin w,((bits[i.val]'i.isLt).2+4))
theorem guess_eq (A : Bank q w b) (t : Fin q) (j : X b) : guess_ A t j=guessJob A t j := by
  simp only [guess_,guessJob,search_eq]

def top_ (A : Bank q w b) (t : Fin q) (k J : ℕ) : Job (List (X b)) :=
  let s:=SortCost.sort (fun i j=>Register.magLe (A t none j).1 (A t none i).1) b (addresses b)
  let xs:=s.1.take (2*k)
  (xs,s.2*(2*J+4)+(b+2)*2^b+xs.length+1)
theorem top_eq (A : Bank q w b) (t : Fin q) (k J : ℕ) : top_ A t k J=topJob A t k J := by
  simp only [top_,topJob,Register.mag_le]

def amount_ (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (j : X b) : Job ℤ :=
  let u:=guess_ A t j
  let y:=A t none j
  let z:=h t u.1
  (if z.1=j then y.1 else 0,u.2+y.2+z.2+b+2)

def candidate_ (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :=
  let T:=top_ A t k J
  let c:=insert_ (guess_ A t) (amount_ h A t) m T.1
  (c.1,c.2+T.2)
theorem candidate_eq (h : Fin q→X w→Job (X b)) (A : Bank q w b) (t : Fin q) (k J : ℕ) (m : Trie.Tree w) :
    candidate_ h A t k J m=candidateJob h A t k J m := by
  have v:amount_ h A t=amount h A t:=by funext j;simp only [amount_,amount,guess_eq]
  simp only [candidate_,candidateJob,top_eq,insert_eq,v,funext (guess_eq A t)]

def prune_ (m : Trie.Tree w) (k : ℕ) :=
  let sorted:=SortCost.sort (fun i j=>Register.magLe (read w m j) (read w m i)) w (keys m)
  let mask:=sorted.1.take k
  let out_:=insert_ (fun i=>(i,1)) (countedRead w m) .empty mask
  (out_.1,out_.2+sorted.2*(2*(w+1)+4)+keyWork m+mask.length+1)
theorem prune_eq (m : Trie.Tree w) (k : ℕ) : prune_ m k=pruneJob m k := by
  simp only [prune_,pruneJob,Register.mag_le,insert_eq]

end Paper7.NormalBarrier.SparseWalshCI.BitWork
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.candidate_eq
#print axioms Paper7.NormalBarrier.SparseWalshCI.BitWork.prune_eq
