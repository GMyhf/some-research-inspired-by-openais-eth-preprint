import Paper7.CircuitLanguageSparseRepaired
import Paper7.CircuitLanguageSparseDensity
import Paper7.CircuitLanguagePrimeGeneratorPrice

/-! Include every exceptional length, construct the true common
weak-solver caller, and keep the input quantifier after the chosen
machine and clock. Only the fixed short relation's NP membership
is used to obtain a weak solver. -/
namespace Paper7.CircuitLanguages.Preparation.Exceptions
open Relativized Counter ReductionLanguages Filter SparseEnvelope

theorem answers (V : Verifier) (a e B k : ℕ) (L : Language)
    (valid : ∀x,L x↔∃y : Fin (a*(x.1+1)^e)→Bool,Accepts V.decider (pair x y))
    (few : ∀n,B≤n→(Sparse.slice L n).card≤2^(Fields.root k n)) (x : Input) :
    (∀q∈list V a e B k x,Sparse.queryLanguage L (k+1) (Fields.word q))↔L x := by
  classical
  let K:=Sparse.queryLanguage L (k+1)
  let qs:=Sparse.questions x.2 (Fields.root k x.1)
  have ok:=correct V a e L valid x
  constructor
  · intro all_
    by_cases short:x.1<B
    · by_contra no
      have bad : test V a e x=false:=Bool.eq_false_iff.mpr (fun yes=>no (ok.mp yes))
      have member : ([]:Word)∈list V a e B k x:=by simp [list,suffix,short,bad]
      exact SparseDensity.no_empty L (k+1) (all_ [] member)
    · have b:=Sparse.word_answers (fun z=>decide (K z)) L (k+1) x.1 (Fields.root k x.1)
        (Fields.minima k x.1).1 (few x.1 (by omega)) (by simp [K]) x.2
      apply b.mp
      simp only [Sparse.solve,List.all_eq_true,decide_eq_true_eq]
      exact fun q h=>all_ q (List.mem_append_left _ h)
  · intro yes q h
    have b:=ok.mpr yes
    have valid_q : q∈qs:=by simpa [list,suffix,b,qs] using h
    exact SparseDensity.accepts_all x L k yes q valid_q

def extraCost (T : ℕ→ℕ) := Scratch.Map.charge 0 (T 0+3) 1+6
theorem billed (V : Verifier) (a e B k : ℕ) (x : Input) (T : ℕ→ℕ) :
    Batch.fee (list V a e B k x) T≤Batch.fee (Sparse.questions x.2 (Fields.root k x.1)) T+extraCost T := by
  unfold list suffix
  split
  · simp only [Batch.fee,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      List.length_nil,List.length_append,List.length_cons,Nat.zero_add,Nat.add_zero]
    unfold extraCost;omega
  · rw [List.append_nil];omega

theorem printing_bound (B k : ℕ) : Bound k (price B k) := by
  have base : Bound k (PrimeStream.rawFee k):=below (PrimeStream.original_price k)
    (fun n=>by unfold PrimeStream.charged;omega)
  have T : Bound k (time B k):=add (add base (constant k 1)) (constant k (5*(B+1)))
  exact add (add T T) (constant k 4)

theorem implications (W : WeakNP) (L : Language) (member : NP L) (small : SparseDensity.Small L)
    (shortNP : ∀k : ℕ,NP (Sparse.queryLanguage L (k+1))) : Strong L := by
  obtain ⟨V,a,e,valid⟩:=member
  apply Cost.all_powers L
  intro k
  obtain ⟨B,few⟩:=(eventually_atTop.mp (SparseDensity.eventually_few L small k))
  let K:=Sparse.queryLanguage L (k+1)
  obtain ⟨D,T,solves,weak⟩:=W K (shortNP k)
  obtain ⟨c,h,limit⟩:=Batch.sparse_price T weak k
  let base:=fun n=>2^(c+h*(Fields.root k n+1))
  let G:=warm (more V a e B k)
  let M:=call G (port 18) (Batch.machine D)
  let P:=price B k
  let F:=fun n=>P n+1+(base n+extraCost T)
  have exp : Bound k F:=add (add (printing_bound B k) (constant k 1))
    (add (show Bound k base from ⟨c,h,fun _=>le_rfl⟩) (constant k (extraCost T)))
  obtain ⟨C,E,cost⟩:=exp
  refine ⟨M,F,C,E,?_,Eventually.of_forall cost⟩
  intro x
  let qs:=list V a e B k x
  obtain ⟨s,sl,ok,head,file⟩:=printed V a e B k x
  obtain ⟨u,lu,done,correct⟩:=Batch.from_decider D T K solves qs
  obtain ⟨t,le,stop,bit⟩:=called G (port 18) (Batch.machine D) x (Scratch.Map.records qs) s u ok head file done
  have lim:= (billed V a e B k x T).trans (Nat.add_le_add_right (limit x.1 x.2) _)
  exact ⟨t,le.trans (Nat.add_le_add (Nat.add_le_add_right sl 1) (lu.trans lim)),stop,
    (congrArg (fun b:Bool=>b=true) bit).to_iff.trans (correct.trans (answers V a e B k L valid few x))⟩
end Paper7.CircuitLanguages.Preparation.Exceptions
#print axioms Paper7.CircuitLanguages.Preparation.Exceptions.implications
