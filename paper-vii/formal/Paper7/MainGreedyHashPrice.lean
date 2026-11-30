import Paper7.MainGreedyHashMatrices
import Paper7.MainGreedyHashRows
import Paper7.MainGreedyHashPrinter

/-! A numerical service receives the emitted F₂ matrix bytes, returns a
fixed-width unweighted count, and supplies the charge for that call.
Queries, row preparation, bit emission, full count comparison and the
prefix traversal are charged on every candidate, including discarded ones. -/
noncomputable section
namespace Paper7.MainGreedy
open DefinitionalCNF

structure Service where
  answer:List Bool→List Bool
  price:List Bool→ℕ

def Correct (n:ℕ) (s:Service):Prop:=∀S:List (SparsePoly n),s.answer (word S)=BitStream.low (n+1) (unweighted S) []
def unpack (w:ℕ) (xs:List Bool):ℕ:=((BitStream.readLow w xs).getD (0,[])).1

def query {n m:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (A:List (Row m)) (r:Row m):Built ℕ:=
  let F:=matrixJob C (r::A)
  let file:=tape F.out
  ⟨unpack (n+1) (s.answer file.out),F.work+file.work+s.price file.out+4*(n+1)+r.length+2⟩

def prepTime (n k L K:ℕ):=1+K*(2+L*slotCap k)+printTime n k L K+4*(n+1)+L+2

theorem priced {n m:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (hs:Correct n s)
    (A:List (Row m)) (r:Row m) (k L K:ℕ) (D:∀i,(C i).length≤k) (size:(r::A).length≤K)
    (width:∀q∈r::A,q.length≤L):
    (query C s A r).out=(alive (cube n) (violation C) (r::A)).length ∧
      (query C s A r).work≤prepTime n k L K+s.price (word (compiled C (r::A))):=by
  let S:=compiled C (r::A)
  have a:=matrix_job C (r::A) k L D width
  have rows_ (f) (mem:f∈S):f.length≤2^k*L:=by
    obtain ⟨t,ht,rfl⟩:=List.mem_map.mp mem;exact (row_size C t k D).1.trans (Nat.mul_le_mul_left _ (width _ ht))
  have degrees (f) (mem:f∈S):∀u∈f,u.length≤k:=by
    obtain ⟨t,_,rfl⟩:=List.mem_map.mp mem;exact (row_size C t k D).2
  have emit:=tape_job S k L K (by simpa [S,compiled] using size) rows_ degrees
  have words:(tape (matrixJob C (r::A)).out).out=word S:=by rw [a.1];exact emit.1
  have fit:unweighted S<2^(n+1):=lt_of_le_of_lt ((List.length_filter_le ..).trans_eq (cube_length n))
    (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  constructor
  · change unpack (n+1) (s.answer _) = _
    rw [words,hs _];simp only [unpack,BitStream.low_inverse _ _ fit [],Option.getD_some];exact unweighted_count ..
  · change (matrixJob C (r::A)).work+(tape (matrixJob C (r::A)).out).work+s.price _+4*(n+1)+r.length+2≤_
    rw [words,a.1]
    change _+(tape S).work+s.price (word S)+4*(n+1)+r.length+2≤prepTime n k L K+s.price (word S)
    have large:=Nat.mul_le_mul_right (2+L*slotCap k) size
    have small:=width r (by simp)
    unfold prepTime;omega

def prefixWork (m:ℕ):ℕ→ℕ
  | 0=>1
  | p+1=>1+2*m+(2*m)*prefixWork m p

theorem prefix_bound (m p:ℕ) (pos:0<m):prefixWork m p≤(p+1)*(2*m+1)*(2*m)^p:=by
  induction p with
  | zero=>simp [prefixWork]
  | succ p ih=>
    have mul_:=Nat.mul_le_mul_left (2*m) ih
    have pw:1≤(2*m)^(p+1):=Nat.pow_pos (by omega)
    calc
      _≤1+2*m+(2*m)*((p+1)*(2*m+1)*(2*m)^p):=Nat.add_le_add_left mul_ _
      _≤(2*m+1)*(2*m)^(p+1)+(p+1)*(2*m+1)*(2*m)^(p+1):=by
        rw [pow_succ] at *;nlinarith only [Nat.mul_le_mul_left (2*m+1) pw]
      _=_:=by ring

def visitPaid {m:ℕ} (w:ℕ) (get:Row m→Built ℕ) (st:Stage m×ℕ) (r:Row m):Stage m×ℕ:=
  let q:=get r
  (bitVisit w (fun _=>q.out) st.1 r,st.2+q.work)

theorem paid_fold {m:ℕ} (w:ℕ) (get:Row m→Built ℕ) (rs:List (Row m)) (st:Stage m×ℕ):
    rs.foldl (visitPaid w get) st=(rs.foldl (bitVisit w (fun r=>(get r).out)) st.1,st.2+total rs (fun r=>(get r).work)):=by
  induction rs generalizing st with
  | nil=>simp [total]
  | cons r rs ih=>
    rw [List.foldl_cons,List.foldl_cons,ih]
    change (_,st.2+(get r).work+total rs _)=(_,st.2+((get r).work+total rs _));rw [Nat.add_assoc];rfl

def stagePaid {n m:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (p:ℕ) (A:List (Row m)):Stage m×ℕ:=
  stream (visitPaid (n+1) (query C s A)) p [] (⟨none,0⟩,prefixWork m p)

theorem fold_agrees {α S:Type} (ls:List α) (f g:S→α→S) (initial:S) (eq_:∀st r,r∈ls→f st r=g st r):
    ls.foldl f initial=ls.foldl g initial:=by
  induction ls generalizing initial with
  | nil=>rfl
  | cons a ls ih=>rw [List.foldl_cons,List.foldl_cons,eq_ initial a (by simp),ih _ (fun st r hr=>eq_ st r (by simp [hr]))]

theorem charged {n m p:ℕ} (C:Fin m→Clause (Fin n)) (s:Service) (hs:Correct n s) (A:List (Row m))
    (k L K:ℕ) (D:∀i,(C i).length≤k) (size:∀r∈rows m p,(r::A).length≤K)
    (width:∀r∈rows m p,∀t∈r::A,t.length≤L) (tariff:ℕ) (qs:∀r∈rows m p,s.price (word (compiled C (r::A)))≤tariff):
    (stagePaid C s p A).1=search p (fun r=>(alive (cube n) (violation C) (r::A)).length) ∧
    (stagePaid C s p A).2≤prefixWork m p+(2*m)^p*(prepTime n k L K+tariff):=by
  have job (r:Row m) (hr:r∈rows m p):=(priced C s hs A r k L K D (size _ hr) (width _ hr))
  simp only [stagePaid,stream_fold,List.reverse_nil,List.nil_append,paid_fold]
  constructor
  · rw [←bit_search (n+1)]
    · simp only [stream_fold,List.reverse_nil,List.nil_append]
      apply fold_agrees;intro st r hr
      simp only [bitVisit,(job r hr).1]
    · intro r _;exact lt_of_le_of_lt ((List.length_filter_le ..).trans_eq (cube_length n))
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n))
  · apply Nat.add_le_add_left
    have all_:=total_le (rows m p) (fun r=>(query C s A r).work) (fun _=>prepTime n k L K+tariff)
      (fun r hr=>(job r hr).2.trans (Nat.add_le_add_left (qs _ hr) _))
    simpa only [total_const,count] using all_

end Paper7.MainGreedy
#print axioms Paper7.MainGreedy.charged
