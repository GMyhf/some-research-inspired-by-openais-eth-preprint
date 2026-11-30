import Paper7.MainUniformSparseCodes
import Paper7.MainUniformMinimum

/-! The branch is the genuine numeric table minimum. Width has first
priority, heart size second, and the physical numeric index breaks ties. -/
noncomputable section
namespace Paper7.MainUniform.SparseCodes
open MainSparse
def slots (n k:ℕ):ℕ:=(k+1)*capacity n k
theorem slots_pos (n k:ℕ):0<slots n k:=Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (Nat.succ_pos _))
abbrev Index (n k:ℕ):=Fin (slots n k)
def parts {n k:ℕ} (i:Index n k):Fin (k+1)×Code n k:=finProdFinEquiv.symm i
def candidate {n k:ℕ} (i:Index n k):Candidate (Fin n):=((parts i).1.val,clause (parts i).2)
def value {n k:ℕ} (i:Index n k):ℕ:=(candidate i).1*(k+1)+(k-(candidate i).2.card)
def score {n k:ℕ} (F:Form (Fin n)) (M:ℕ) (i:Index n k):ℕ:=
  if violation F M (candidate i).1 (candidate i).2 then value i else (k+1)*(k+1)
def index {n:ℕ} (k:ℕ) (F:Form (Fin n)) (M:ℕ):Index n k:=Minimum.chosen (slots_pos n k) (score F M)
def choose {n:ℕ} (k:ℕ) (F:Form (Fin n)) (M:ℕ):Option (Candidate (Fin n)):=
  let p:=candidate (index k F M);if violation F M p.1 p.2 then some p else none
theorem value_lt {n k:ℕ} (i:Index n k):value i<(k+1)*(k+1):=by
  have width:(candidate i).1≤k:=Nat.le_of_lt_succ (parts i).1.isLt
  have m:=Nat.mul_le_mul_right (k+1) width
  unfold value;rw [Nat.succ_mul k];omega
theorem candidate_complete {n k M:ℕ} (F:Form (Fin n)) (w:widthAtMost F k) (mp:0<M) (p:Candidate (Fin n))
    (yes:violation F M p.1 p.2):∃i:Index n k,candidate i=p:=by
  obtain ⟨C,hC⟩:=selected_witness mp yes
  obtain ⟨inF,eq_,_⟩:=Finset.mem_filter.mp hC
  have small:p.1≤k:=eq_ ▸ w C inF
  obtain ⟨j,h⟩:=cover p.2 (yes.2.1.le.trans small)
  let c:Fin (k+1):=⟨p.1,Nat.lt_succ_of_le small⟩
  refine ⟨finProdFinEquiv (c,j),?_⟩;unfold candidate parts;rw [Equiv.symm_apply_apply];exact Prod.ext rfl h
theorem order {n k:ℕ} (i j:Index n k) (cost:value i≤value j):before (candidate i) (candidate j):=by
  let p:=candidate i;let q:=candidate j
  have wp:p.2.card≤k:=narrow (parts i).2
  have wq:q.2.card≤k:=narrow (parts j).2
  change p.1*(k+1)+(k-p.2.card)≤q.1*(k+1)+(k-q.2.card) at cost
  change p.1<q.1 ∨ p.1=q.1∧q.2.card≤p.2.card
  rcases Nat.lt_trichotomy p.1 q.1 with lt_|h|gt
  · exact Or.inl lt_
  · exact Or.inr ⟨h,by rw [h] at cost;omega⟩
  · have smaller:=Nat.mul_le_mul_right (k+1) gt;rw [Nat.succ_mul] at smaller;omega
theorem none_iff {n k M:ℕ} (F:Form (Fin n)) (w:widthAtMost F k) (mp:0<M):
    choose k F M=none↔∀p:Candidate (Fin n),¬violation F M p.1 p.2:=by
  let a:=index k F M
  constructor
  · intro none_ p v;obtain ⟨j,h⟩:=candidate_complete F w mp p v
    have not_:¬violation F M (candidate a).1 (candidate a).2:=by
      intro good;have bad:choose k F M=some (candidate a):=by simpa only [choose] using (if_pos good)
      rw [none_] at bad;contradiction
    have cmp:score F M a≤score F M j:=Minimum.best (slots_pos n k) (score F M) j
    have vj:violation F M (candidate j).1 (candidate j).2:=h ▸ v
    rw [score,if_neg not_,score,if_pos vj] at cmp;exact (value_lt j).not_ge cmp
  · intro no;exact if_neg (no _)
theorem optimal {n k M:ℕ} (F:Form (Fin n)) (w:widthAtMost F k) (mp:0<M) (p:Candidate (Fin n)) (h:choose k F M=some p):
    Optimal F M p:=by
  let a:=index k F M;let q:=candidate a
  change (if violation F M q.1 q.2 then some q else none)=some p at h
  split at h
  next v=>
    obtain rfl:=Option.some.inj h
    refine ⟨v,?_⟩;intro u vu;obtain ⟨j,rfl⟩:=candidate_complete F w mp u vu
    have cmp:score F M a≤score F M j:=Minimum.best (slots_pos n k) (score F M) j
    rw [score,if_pos v,score,if_pos vu] at cmp
    exact order _ _ cmp
  next=>contradiction
theorem stopped {n k M:ℕ} (F:Form (Fin n)) (w:widthAtMost F k) (mp:0<M) (h:choose k F M=none):pick F M=none:=by
  cases z:pick F M with
  | none=>rfl
  | some p=>exact False.elim (((none_iff F w mp).mp h p) (pick_optimal F mp p z).valid)
end Paper7.MainUniform.SparseCodes
#print axioms Paper7.MainUniform.SparseCodes.optimal
#print axioms Paper7.MainUniform.SparseCodes.stopped
