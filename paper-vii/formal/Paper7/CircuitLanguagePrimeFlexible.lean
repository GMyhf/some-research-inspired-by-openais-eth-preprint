import Paper7.CircuitLanguagePrimeGeneratorPrice
import Paper7.CircuitLanguageResiduePolynomial

/-! The same physical trial-and-record machine permits any positive
quota independently of the unary padding on its queries. -/
namespace Paper7.CircuitLanguages.Preparation.PolynomialPrimes
open Relativized Counter ReductionLanguages PrimeStream

def words (x : Input) (d Q : ℕ):=(Sparse.first Q).map (fun p=>(Sparse.Question.mk d x.1 p (Sparse.scan p x.1 x.2 0)).write)
def limit_ (n d Q : ℕ):=n+d+Sparse.limit Q+1
def fee (n d Q : ℕ):=let B:=limit_ n d Q;B*(roundFee B+2)

theorem sweep_actual (x : Input) (d Q : ℕ) (positive : 0<Q) (A : Word→Bool) :
    Runs sweep x A (hold x.1 d Q 2 0 0 [] 0)
      (hold x.1 d 0 (PrimeStop.stop Q) 0 0 (Scratch.Map.records (words x d Q)) 0) (fee x.1 d Q) := by
  let n:=x.1
  let N:=PrimeStop.stop Q-2
  let B:=limit_ n d Q
  have lower:=PrimeStop.base Q positive
  have term : N+2=PrimeStop.stop Q:=Nat.sub_add_cancel lower
  have cap:=PrimeStop.cap Q
  have maximum : N≤B:=by dsimp only [N,B,limit_] at *;omega
  let s:=stage x d Q
  have en (i : ℕ) (lo : i<N) : Control.guardAt (fun sn : Snap 18=>!(sn.zero 14)) x (s i)=true := by
    have before:=PrimeStop.before Q (i+2) (by omega)
    change (!(decide (Q-(PrimeStop.found (i+2)).length=0)))=true
    simp [show Q-(PrimeStop.found (i+2)).length≠0 from by omega]
  have stop : Control.guardAt (fun sn : Snap 18=>!(sn.zero 14)) x (s N)=false := by
    change (!(decide (Q-(PrimeStop.found (N+2)).length=0)))=false
    rw [term,PrimeStop.complete];simp
  have body (i : ℕ) (lo : i<N) : Runs round_ x A (s i) (s (i+1)) (roundFee B) := by
    let p:=i+2
    have hp : p≤B:=by dsimp only [p,B,limit_] at *;omega
    have a:=round_run x d (Q-(PrimeStop.found p).length) p B (tally x d i) A (by dsimp [p];omega)
      (by dsimp [B,limit_,n];omega) (by dsimp [B,limit_];omega) hp
    have same : s (i+1)=
        hold n d ((Q-(PrimeStop.found p).length)-(Sparse.trial p).toNat) (p+1) 0 0 (tally x d i++added x d p) 0 := by
      change hold n d (Q-(PrimeStop.found (p+1)).length) (p+1) 0 0 ((PrimeStop.found (p+1)).flatMap (bytes x d)) 0=_
      rw [PrimeStop.next]
      cases h:Sparse.trial p <;>simp [h,tally,p,added,List.flatMap_append,Nat.sub_sub]
    rw [same];exact a
  have all_:=Control.rounds _ round_ x A N (roundFee B) s en stop body
  have first : s 0=hold n d Q 2 0 0 [] 0 := by
    simp only [s,stage,tally,Nat.zero_add,PrimeStop.two,List.length_nil,Nat.sub_zero,List.flatMap_nil];rfl
  have last_ : s N=hold n d 0 (PrimeStop.stop Q) 0 0 (Scratch.Map.records (words x d Q)) 0 := by
    simp only [s,stage,tally,term,PrimeStop.exact_list,(Sparse.exact_list Q).1,Nat.sub_self,words,Scratch.Map.records,
      List.flatMap_map];rfl
  rw [first,last_] at all_
  exact run_more all_ (Nat.mul_le_mul_right _ maximum)


theorem count (x : Input) (d Q : ℕ):(words x d Q).length=Q:=by rw [words,List.length_map,(Sparse.exact_list Q).1]

theorem correct (L : Language) (k : ℕ) (x : Input) (d Q : ℕ) (guard : x.1≤d^k)
    (enough : x.1*(Sparse.slice L x.1).card<Q) :
    (∀u∈words x d Q,Sparse.queryLanguage L k (Fields.word u)) ↔ L x:=by
  classical
  let Y:=Sparse.slice L x.1
  have prime (p : ℕ) (h : p∈Sparse.first Q):= ((Sparse.exact_list Q).2.2 p h).1
  have each (p : ℕ) (h : p∈Sparse.first Q) :
      Sparse.queryLanguage L k (Fields.word (Sparse.Question.mk d x.1 p (Sparse.scan p x.1 x.2 0)).write) ↔
      ∃y∈Y,FiniteThreshold.number y%p=FiniteThreshold.number x.2%p:=by
    have pr:=prime p h
    simp [Sparse.queryLanguage,Fields.bits_word,Sparse.Question.roundtrip,Sparse.residueQuestion,guard,pr.one_lt,
      Sparse.scan_value p pr.pos x.1 x.2 0 pr.pos,Y,Sparse.slice]
  constructor
  · intro yes
    by_contra no
    have absent : x.2∉Y:=by simpa [Y,Sparse.slice] using no
    have incl_ : (Sparse.first Q).toFinset⊆Sparse.excluded x.2 Y:=by
      intro p hp;have in_:=List.mem_toFinset.mp hp
      obtain ⟨y,mem,eq⟩:=(each p in_).mp (yes _ (List.mem_map.mpr ⟨p,in_,rfl⟩))
      have ne:x.2≠y:=fun equal=>absent (equal ▸ mem)
      exact Finset.mem_biUnion.mpr ⟨y,mem,Nat.mem_primeFactors.mpr ⟨prime p in_,NormalBarrier.Isolation.gap_dvd eq.symm,(Sparse.gap_bounds x.2 y ne).1.ne'⟩⟩
    have cap:=(Finset.card_le_card incl_).trans (Sparse.excluded_count x.2 Y absent)
    rw [List.toFinset_card_of_nodup (Sparse.exact_list Q).2.1,(Sparse.exact_list Q).1] at cap
    exact Nat.not_lt_of_ge cap enough
  · intro yes u mem;obtain ⟨p,inside,rfl⟩:=List.mem_map.mp mem
    exact (each p inside).mpr ⟨x.2,by simpa [Y,Sparse.slice] using yes,rfl⟩

end Paper7.CircuitLanguages.Preparation.PolynomialPrimes
#print axioms Paper7.CircuitLanguages.Preparation.PolynomialPrimes.sweep_actual
#print axioms Paper7.CircuitLanguages.Preparation.PolynomialPrimes.correct
