import Paper7.MainGreedyHashCopies

/-! Meter the nested bit-list renderer, including the copied child bits,
length fields, and the binary emission of each variable address. -/
namespace Paper7.MainGreedy

def gather {α:Type} (emit_:α→Built (List Bool)):List α→Built (List Bool)
  | []=>⟨[],1⟩
  | x::xs=>let child:=emit_ x; let tail:=gather emit_ xs
           ⟨child.out++tail.out,child.work+child.out.length+tail.work+2⟩
def printList {α:Type} (emit_:α→Built (List Bool)) (xs:List α):Built (List Bool):=
  let inside:=gather emit_ xs
  ⟨header xs.length++inside.out,inside.work+3*(xs.length+1)⟩

theorem gathered {α:Type} (emit_:α→Built (List Bool)) (xs:List α) (L T:ℕ)
    (hc:∀x∈xs,(emit_ x).work≤T) (hs:∀x∈xs,(emit_ x).out.length≤L):
    (gather emit_ xs).out=xs.flatMap (fun x=>(emit_ x).out) ∧ (gather emit_ xs).work≤1+xs.length*(T+L+2):=by
  induction xs with
  | nil=>simp [gather]
  | cons a xs ih=>
    obtain ⟨out,bound⟩:=ih (fun x hx=>hc x (by simp [hx])) (fun x hx=>hs x (by simp [hx]))
    simp only [gather,List.flatMap_cons,out,List.length_cons,Nat.add_one_mul,true_and]
    have cost:=hc a (by simp);have len:=hs a (by simp);omega

def printBound (q T L:ℕ):=1+q*(T+L+2)+3*(q+1)
theorem printed {α:Type} (emit_:α→Built (List Bool)) (xs:List α) (q L T:ℕ) (length_:xs.length≤q)
    (hc:∀x∈xs,(emit_ x).work≤T) (hs:∀x∈xs,(emit_ x).out.length≤L):
    (printList emit_ xs).out=binaryList (fun x=>(emit_ x).out) xs ∧ (printList emit_ xs).work≤printBound q T L:=by
  obtain ⟨e,h⟩:=gathered emit_ xs L T hc hs
  refine ⟨by simp [printList,binaryList,e],?_⟩
  change (gather emit_ xs).work+3*(xs.length+1)≤_
  have mul_:=Nat.mul_le_mul_right (T+L+2) length_
  unfold printBound;omega

def nameJob {n:ℕ} (i:Fin n):Built (List Bool):=⟨nameBits i,(Nat.clog 2 n+1)^2⟩
def tape {n:ℕ} (S:List (SparsePoly n)):=printList (printList (printList nameJob)) S
def printTime (n k L K:ℕ):=let w:=Nat.clog 2 n
  printBound K (printBound (2^k*L) (printBound k ((w+1)^2) w) (termBits n k)) (rowBits n k L)

theorem flat_eq {α β:Type} (f g:α→List β) (xs:List α) (eq_:∀a∈xs,f a=g a):xs.flatMap f=xs.flatMap g:=by
  induction xs with
  | nil=>rfl
  | cons a xs ih=>rw [List.flatMap_cons,List.flatMap_cons,eq_ a (by simp),ih (fun x hx=>eq_ x (by simp [hx]))]

theorem tape_job {n:ℕ} (S:List (SparsePoly n)) (k L K:ℕ) (len:S.length≤K)
    (rows_:∀r∈S,r.length≤2^k*L) (terms:∀r∈S,∀t∈r,t.length≤k):
    (tape S).out=word S ∧ (tape S).work≤printTime n k L K:=by
  let w:=Nat.clog 2 n
  have name (j:Fin n):(nameJob j).out.length≤w:=by simp [nameJob,nameBits,BitStream.low_length,w]
  have term (t:List (Fin n)) (lt_:t.length≤k):
      (printList nameJob t).out=binaryList nameBits t ∧ (printList nameJob t).work≤printBound k ((w+1)^2) w:=
    printed nameJob t k w ((w+1)^2) lt_ (fun _ _=>le_rfl) (fun j _=>name j)
  have size_t (t:List (Fin n)) (lt_:t.length≤k):(binaryList nameBits t).length≤termBits n k:=
    (list_size _ _ w (fun j _=>name j)).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ lt_) 1)
  have row (r:SparsePoly n) (hr:r∈S):
      (printList (printList nameJob) r).out=binaryList (binaryList nameBits) r ∧
        (printList (printList nameJob) r).work≤printBound (2^k*L) (printBound k ((w+1)^2) w) (termBits n k):=by
    have out:=printed (printList nameJob) r (2^k*L) (termBits n k) (printBound k ((w+1)^2) w) (rows_ r hr)
      (fun t ht=>(term t (terms r hr t ht)).2) (fun t ht=>by rw [(term t (terms r hr t ht)).1];exact size_t t (terms r hr t ht))
    refine ⟨out.1.trans ?_,out.2⟩
    unfold binaryList;congr 1;apply flat_eq;intro t ht;exact (term t (terms r hr t ht)).1
  have size_r (r:SparsePoly n) (hr:r∈S):(binaryList (binaryList nameBits) r).length≤rowBits n k L:=
    (list_size _ _ (termBits n k) (fun t ht=>size_t t (terms r hr t ht))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (rows_ r hr)) 1)
  have all_:=printed (printList (printList nameJob)) S K (rowBits n k L) _ len (fun r hr=>(row r hr).2)
    (fun r hr=>by rw [(row r hr).1];exact size_r r hr)
  refine ⟨all_.1.trans ?_,all_.2⟩
  unfold word binaryList;congr 1;apply flat_eq;intro r hr;exact (row r hr).1

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.tape_job
