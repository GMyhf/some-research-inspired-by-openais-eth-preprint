import Paper7.CircuitLanguageBatchDecision
import Paper7.CircuitLanguageCalls

/-! Charge the real reusable ordinary solver on exactly the original
residue inquiries. A printer can feed the solver directly through
the original two-track tape handoff. -/
namespace Paper7.CircuitLanguages.Preparation.Batch
open Relativized Counter ReductionLanguages WordSimulation.MultiTape Fields

theorem sum_le {X : Type} (xs : List X) (f : X→ℕ) (b : ℕ) (small : ∀x∈xs,f x≤b) :
    (xs.map f).sum≤xs.length*b := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (Nat.add_le_add (small x List.mem_cons_self) (ih fun y h=>small y (List.mem_cons_of_mem _ h))).trans_eq (Nat.add_comm ..)

theorem sparse_price (T : ℕ→ℕ) (weak : ReductionCalls.Subexponential T) (k : ℕ) :
    ∃a b : ℕ,∀(n : ℕ) (x : Fin n→Bool),fee (Sparse.questions x (root k n)) T≤2^(a+b*(root k n+1)) := by
  obtain ⟨C,time⟩:=Cost.weak_envelope T weak
  refine ⟨C+140,20*(k+2),fun n x=>?_⟩
  let d:=root k n
  let qs:=Sparse.questions x d
  let B:=129+19*(k+2)*d
  let H:=(k+2)*d+2
  let R:=2^(C+B)
  have guard:= (minima k n).1
  have many : qs.length≤2^H:= (Sparse.question_count x d).le.trans (Cost.queries_exp (k+1) n d guard)
  have bb : B≤R:=(Nat.lt_two_pow_self (n:=B)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have pos : 1≤R:=Nat.one_le_two_pow
  let f:=fun q : Word=>Scratch.Map.charge q.length (T q.length+3) 1
  have per (q : Word) (h : q∈qs) : f q≤50*R := by
    have len : q.length≤B:=Sparse.issued_size (k+1) n d guard x q h
    have local_ : T q.length≤R:=(time _).trans ((Nat.mul_le_mul (Nat.lt_two_pow_self (n:=C)).le
      (Nat.pow_le_pow_right (by decide) len)).trans_eq (pow_add 2 C B).symm)
    unfold f Scratch.Map.charge;omega
  have sum:=sum_le qs f (50*R) per
  have count : qs.length+1≤2^(H+1):=by rw [pow_succ];have h:=Nat.two_pow_pos H;omega
  have fit : fee qs T≤(qs.length+1)*(64*R) := by
    change (qs.map f).sum+3*qs.length+2+1+(3*qs.length+6+1+1)≤_
    have mult:=Nat.mul_le_mul_left qs.length pos
    nlinarith only [sum,mult,pos]
  calc
    fee qs T ≤ (qs.length+1)*(64*R) := fit
    _ ≤ 2^(H+1)*(2^6*2^(C+B)) := Nat.mul_le_mul_right _ count
    _ = 2^(H+1+(6+(C+B))) := by rw [pow_add 2 (H+1) (6+(C+B)),pow_add 2 6 (C+B)]
    _ ≤ 2^(C+140+20*(k+2)*(d+1)) := Nat.pow_le_pow_right (by decide) (by dsimp only [B,H];nlinarith)

def source (x : Input) (k : ℕ) := Scratch.Map.records (Sparse.questions x.2 (root k x.1))

theorem invoked (G : Decider) (p : Fin G.k) (k : ℕ) (P : ℕ→ℕ)
    (printed : PrintsWithin G p (fun x=>Fields.word (source x k)) P)
    (L : Language) (D : Decider) (T : ℕ→ℕ) (correct : ReductionLanguages.DecidesWithin D (Sparse.queryLanguage L (k+1)) T)
    (x : Input) (few : (Sparse.slice L x.1).card≤2^(root k x.1)) :
    let M:=call G p (machine D)
    ∃t≤P x.1+1+fee (Sparse.questions x.2 (root k x.1)) T,let C:=run M.machine (M.initial x) t
      M.stopped C ∧ (C.register M.accept=true↔L x) := by
  classical
  let d:=root k x.1
  let qs:=Sparse.questions x.2 d
  let K:=Sparse.queryLanguage L (k+1)
  obtain ⟨s,ls,ready,head,file⟩:=printed x
  obtain ⟨u,lu,stop,answer⟩:=from_decider D T K correct qs
  obtain ⟨t,lt,done,bit⟩:=called G p (machine D) x (source x k) s u ready head file stop
  have all:=Sparse.word_answers (fun q=>decide (K q)) L (k+1) x.1 d (minima k x.1).1 few (by simp [K]) x.2
  have choice : (∀q∈qs,K (Fields.word q))↔L x:=by simpa only [Sparse.solve,qs,List.all_eq_true,decide_eq_true_eq] using all
  exact ⟨t,lt.trans (Nat.add_le_add (Nat.add_le_add_right ls 1) lu),done,(congrArg (fun b:Bool=>b=true) bit).to_iff.trans (answer.trans choice)⟩
end Paper7.CircuitLanguages.Preparation.Batch
#print axioms Paper7.CircuitLanguages.Preparation.Batch.sparse_price
#print axioms Paper7.CircuitLanguages.Preparation.Batch.invoked
