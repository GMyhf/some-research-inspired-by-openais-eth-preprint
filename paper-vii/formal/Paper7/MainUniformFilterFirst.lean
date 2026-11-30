import Paper7.MainUniformFilterRank

/-! The first occupied row in original order, with zero denoting no hit. A found
row returns its true index plus one, including when the first row is index zero. -/
noncomputable section
namespace Paper7.MainUniform.FilterRank
open NativeDfsControl NativeDfsControl.Files Numbers Labels
open scoped BigOperators

def firstCode {n:ℕ} (m:Fin n→Bool):ℕ:=((List.finRange n).find? m).elim 0 (fun i=>i.val+1)

theorem before_zero {n:ℕ} (m:Fin n→Bool) (i:Fin n):before m i.val=0↔∀j < i,¬m j=true:=by
  rw [before,Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem];simp only [earlier,active,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h j lt_ yes;exact h j ⟨yes,lt_⟩
  · intro h j act;exact h j act.2 act.1

theorem first_flag {n:ℕ} (m:Fin n→Bool) (i:Fin n):m i=true ∧ before m i.val=0↔(List.finRange n).find? m=some i:=by
  rw [before_zero];have e:List.finRange n=List.ofFn (id:Fin n→Fin n):=by simp [List.ofFn_eq_map]
  rw [e];exact (List.find?_ofFn_eq_some_of_injective Function.injective_id).symm

theorem sum_first {n:ℕ} (m:Fin n→Bool):
    (∑i:Fin n,if m i=true ∧ before m i.val=0 then i.val+1 else 0)=firstCode m:=by
  simp only [first_flag,firstCode];cases a:(List.finRange n).find? m with
  | none=>simp
  | some j=>simp

theorem first_ {α:Type} (s:α→Word) (n:α→ℕ) (m:(x:α)→Fin (n x)→Bool) (pos:∀x,0<n x) (size:N s n)
    (data_:Computes s (fun x=>List.ofFn (m x))):N s (fun x=>firstCode (m x)):=by
  let row:=fun z:Σx,Fin (n x)=>pair (s z.1) (tally z.2.val)
  have old:Computes row (s∘Sigma.fst):=(copy row).computes.first
  have ix:N row (fun z=>z.2.val):=(copy row).computes.second
  have raw:=old.then_ (data_.reindex Sigma.fst)
  have uses:=bit_ row (n∘Sigma.fst) (fun z=>m z.1) Sigma.snd raw ix
  have prefix_:=all_prefix row (n∘Sigma.fst) (fun z=>m z.1) (fun z=>z.2.val) (old.then_ (size.reindex Sigma.fst)) ix raw
  have hit:=equals prefix_ (const row 0)
  let f:=fun (x:α) (i:Fin (n x))=>if m x i=true ∧ before (m x) i.val=0 then i.val+1 else 0
  have at_:N row (fun z=>f z.1 z.2):=by
    apply (chooseN uses (chooseN hit (plus ix (const row 1)) (const row 0)) (const row 0)).congr
    intro z;dsimp only [f];simp only [decide_eq_true_eq];by_cases h:m z.1 z.2=true <;>simp [h]
  exact (sumFin s n f pos size at_).congr (fun x=>congrArg tally (sum_first (m x)))
end Paper7.MainUniform.FilterRank
#print axioms Paper7.MainUniform.FilterRank.first_flag
#print axioms Paper7.MainUniform.FilterRank.first_
