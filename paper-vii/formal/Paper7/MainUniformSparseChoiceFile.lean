import Paper7.MainUniformSparseBranchFile

/-! Actual tape comparisons select the width-first violation and emit both
normalized child masks. The same program reports a terminal mask when
there is no violation. -/
noncomputable section
namespace Paper7.MainUniform.SparseBits
open MainSparse SparseCodes SparseLogic NativeDfsControl NativeDfsControl.Files Numbers SumDispatch
variable {α:Type} {s:α→Word} {n M:α→ℕ} {k:ℕ} {F:(x:α)→Form (Fin (n x))}
theorem choiceFields (nv:N s n) (i:(x:α)→Index (n x) k) (ix:N s (fun x=>(i x).val)):
    N s (fun x=>(parts (i x)).1.val) ∧ N s (fun x=>(parts (i x)).2.val):=by
  have pos (x:α):0<capacity (n x) k:=Nat.pow_pos (Nat.succ_pos _)
  exact ⟨quot ix (rank_ k nv) pos,rem_ ix (rank_ k nv) pos⟩
theorem violation_ (nv:N s n) (mu:N s M) (mp:∀x,0<M x) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k)
    (i:(x:α)→Index (n x) k) (ix:N s (fun x=>(i x).val)):Test s (fun x=>violation (F x) (M x) (candidate (i x)).1 (candidate (i x)).2):=by
  let Q:=fun x=>capacity (n x) k
  let H:=fun x=>(candidate (i x)).2;let c:=fun x=>(candidate (i x)).1
  obtain ⟨c_,h_⟩:=choiceFields nv i ix
  have heart:Reader s n H:=coded nv (fun x=>(parts (i x)).2) h_
  have u:=size_ nv heart
  have pri:=column k nv
  have inner:=and_ (natural (size_ (earlierN nv) pri) (earlierN c_)) (subset_ (earlierN nv) (lift heart Sigma.fst (source s Q)) pri)
  have d:=count_ nv db width (fun x C=>C.card=c x ∧ H x⊆C) inner
  have power:=TupleWords.Grid.power s M (fun x=>c x-(H x).card) (fun x=>M x^k) mp (fun x=>
    Nat.pow_le_pow_right (mp x) ((Nat.sub_le ..).trans (Nat.le_of_lt_succ (parts (i x)).1.isLt))) mu (minus c_ u) (timesPower k mu)
  apply replace (and_ (below (const s 0) u) (and_ (below u c_) (le_ power d)));intro x
  change (_ ∧ _ ∧ _)↔(H x).Nonempty ∧ _ ∧ _;rw [Finset.card_pos];rfl
theorem score_ (nv:N s n) (mu:N s M) (mp:∀x,0<M x) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k)
    (i:(x:α)→Index (n x) k) (ix:N s (fun x=>(i x).val)):N s (fun x=>score (F x) (M x) (i x)):=by
  obtain ⟨c,h⟩:=choiceFields nv i ix
  have sz:=size_ nv (coded nv (fun x=>(parts (i x)).2) h)
  have cost:=plus (mul c (const s (k+1))) (minus (const s k) sz)
  have yes:=violation_ nv mu mp db width i ix
  apply (SparseLogic.choose yes cost (const s ((k+1)*(k+1)))).congr;intro x
  simp only [score,value,candidate]
theorem winner (nv:N s n) (mu:N s M) (mp:∀x,0<M x) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k):
    N s (fun x=>(index k (F x) (M x)).val):=by
  let sz:=fun x=>slots (n x) k
  have fields:=score_ (earlierN (n:=sz) nv) (earlierN mu) (fun z=>mp z.1) (transport db Sigma.fst (source s sz))
    (fun z=>width z.1) (fun z:Item sz=>z.2) (ordinal s sz)
  exact Minimum.computed s sz (fun x=>score (F x) (M x)) (fun x=>slots_pos (n x) k) (mul (const s (k+1)) (rank_ k nv)) fields
def report (k:ℕ) {n:ℕ} (F:Form (Fin n)) (M:ℕ):Word:=match SparseCodes.choose k F M with
  | none=>pair [false] []
  | some p=>pair [true] (pair (form k (child F p false)) (form k (child F p true)))
theorem decision (kpos:0<k) (nv:N s n) (mu:N s M) (mp:∀x,0<M x) (db:Matrix s n k F) (width:∀x,widthAtMost (F x) k):
    Computes s (fun x=>report k (F x) (M x)):=by
  let i:=fun x=>index k (F x) (M x)
  have ix:=winner nv mu mp db width
  obtain ⟨c,h⟩:=choiceFields nv i ix
  have left:=toTape nv (left_ nv width db (fun x=>(parts (i x)).2) h c)
  have right:=toTape nv (right_ nv kpos width db (fun x=>(parts (i x)).2) h c)
  have yes:=violation_ nv mu mp db width i ix
  apply (Loops.choose yes ((constant s [true]).computes.both (left.both right)) (constant s (pair [false] [])).computes).congr;intro x
  dsimp only
  by_cases g:violation (F x) (M x) (candidate (i x)).1 (candidate (i x)).2
  · have branch:SparseCodes.choose k (F x) (M x)=some (candidate (i x)):=if_pos g
    rw [report,branch,if_pos (SparseLogic.yes.mpr g)]
    dsimp only;rw [left_eq,right_eq];rfl
  · have stopped:SparseCodes.choose k (F x) (M x)=none:=if_neg g
    rw [report,stopped,if_neg (fun h=>g (SparseLogic.yes.mp h))]
end Paper7.MainUniform.SparseBits
#print axioms Paper7.MainUniform.SparseBits.winner
#print axioms Paper7.MainUniform.SparseBits.decision
