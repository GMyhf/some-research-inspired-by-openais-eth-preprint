import SharpFlowerFullScan

namespace ETHSharpOuter.SparseDfs.Flower
open ETHSharpOuter.PhysicalGreedy
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)

theorem best_exact_earliest (s : ℕ→ℕ) (top j : ℕ)
    (nontrivial : (bestAfter s top j).2<top) :
    (bestAfter s top j).1 < j ∧
    s (bestAfter s top j).1=(bestAfter s top j).2 ∧
    ∀ (i : ℕ), i < j → s i = (bestAfter s top j).2 → (bestAfter s top j).1 ≤ i := by
  induction j with
  | zero => simp [bestAfter] at nontrivial
  | succ j ih =>
    by_cases better : s j < (bestAfter s top j).2
    · simp only [bestAfter,if_pos better]
      refine ⟨by omega,True.intro,?_⟩
      intro i hi he
      by_contra! g
      have h := best_value_le s top j i g
      omega
    · simp only [bestAfter,if_neg better] at nontrivial ⊢
      obtain ⟨b,score,first⟩ := ih nontrivial
      refine ⟨by omega,score,?_⟩
      intro i hi he
      by_cases h:i<j
      · exact first i h he
      · omega

/-- The sentinel is retained exactly when no numeric position has a
strictly lower score. Otherwise the numeric winner is the first legal
position with the least score. -/
theorem actual_winner_semantics {k : ℕ} (x : ScanInput k) :
    let top := (k+1)*(k+1)
    let best := x.incumbent x.limit
    (best.2=top ↔ ∀ (i : ℕ), i < x.limit → top ≤ x.cost i) ∧
    (best.2<top → best.1<x.limit ∧ x.cost best.1=best.2 ∧
      ∀ (i : ℕ), i < x.limit → best.2 ≤ x.cost i ∧ (x.cost i=best.2 → best.1 ≤ i)) := by
  let top := (k+1)*(k+1)
  let best := bestAfter x.cost top x.limit
  change (best.2=top ↔ ∀ (i : ℕ), i < x.limit → top ≤ x.cost i) ∧ (_ → _)
  have ge : ∀ i<x.limit, best.2≤x.cost i := best_value_le _ _ _
  constructor
  · constructor
    · intro h i hi
      exact h ▸ ge i hi
    · intro h
      have le : best.2≤top := best_count_fit x.cost top x.limit
      by_contra! bad
      have less : best.2<top := by omega
      obtain ⟨fit,same,_⟩ := best_exact_earliest x.cost top x.limit less
      have high := h best.1 fit
      have same' : x.cost best.1=best.2 := same
      rw [same'] at high
      omega
  · intro h
    obtain ⟨lt,he,first⟩ := best_exact_earliest x.cost top x.limit h
    exact ⟨lt,he,fun i hi=>⟨ge i hi,first i hi⟩⟩

/-- Start with the actual normalized row file. The physical bootstrap
writes the rank counters and sentinel rather than asking the input to
supply them. -/
theorem scan_bootstrap (k : ℕ) :
    Prints (ScanInput.body (k:=k)) (fun x=>x.state 0) := by
  let s := ScanInput.body (k:=k)
  have n : Prints s (fun x=>tally x.n) := fst_ _ _
  have p := (n.both (copy s)).then_ ((actual_initial_position k).reindex (fun x : ScanInput k=> (x.n,x.body)))
  apply (p.both (constant s (pair (tally 0) (tally ((k+1)*(k+1)))))).congr
  intro x
  simp [ScanInput.state,ScanInput.coord,ScanInput.cap,ScanInput.winner,
    ScanInput.incumbent,bestAfter,initialPosition,Position.input]

theorem actual_from_rows (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K e : ℕ, ∃ T W : ScanInput k→ℕ→ℕ,
    ∀ x : ScanInput k,
      let prep := A*(x.body.length+1)^a
      let fixed := K*((x.state 0).length+(x.state x.limit).length+1)^e
      ∃ t≤prep+1+fixed+spent x.state (T x) x.limit,
        FileCall.Returns Z o (Fields.word x.body) (Fields.word (x.state x.limit)) t
          (max prep (max fixed (spaceAt x.state (W x) x.limit))) := by
  obtain ⟨D,d,K,e,T,W,go⟩ := actual_full_scan k
  obtain ⟨Z,o,A,a,boot⟩ := forward (scan_bootstrap k) D d
  refine ⟨Z,o,A,a,K,e,T,W,?_⟩
  intro x
  obtain ⟨t,ht,ret⟩ := go x
  obtain ⟨v,hv,done_⟩ := boot x _ t _ ret
  exact ⟨v,by omega,done_⟩

#print axioms actual_from_rows
#print axioms actual_winner_semantics
end ETHSharpOuter.SparseDfs.Flower



