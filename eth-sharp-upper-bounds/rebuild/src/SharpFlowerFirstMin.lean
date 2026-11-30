import SharpFlowerCandidate

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsLeaf.MaskFile (takeBit choose mask)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter

structure Entry (d : ℕ) where
  cand : Candidate d
  rank : Word
  bestRank : Word
  bestCost : ℕ

def Entry.input {d : ℕ} (a : Entry d) : Word :=
  pair a.cand.input (pair a.rank (pair a.bestRank (tally a.bestCost)))

def Entry.score {d : ℕ} (k : ℕ) (a : Entry d) : ℕ :=
  if a.cand.violation then a.cand.q.target*(k+1)+(k-a.cand.q.H.card) else (k+1)*(k+1)

def Entry.result {d : ℕ} (k : ℕ) (a : Entry d) : Word :=
  if a.score k<a.bestCost then pair a.rank (tally (a.score k)) else pair a.bestRank (tally a.bestCost)

private def scoreTerm (k : ℕ) : Term 2 :=
  ((Term.var 0).times (.constant (k+1))).plus ((Term.constant k).minus (.var 1))

theorem update_printer (k d : ℕ) :
    Prints (fun a : Entry d=>pair [decide a.cand.violation] a.input) (Entry.result k) := by
  classical
  let src := fun a : Entry d=>pair [decide a.cand.violation] a.input
  have b : Prints src (fun a : Entry d=>[decide a.cand.violation]) := fst_ _ _
  have p : Prints src (fun a : Entry d=>pair a.cand.input (pair a.rank (pair a.bestRank (tally a.bestCost)))) := snd_ _ _
  have q : Prints src (fun a : Entry d=>pair (tally a.cand.M) (frame a.cand.q.H a.cand.q.target a.cand.q.w 0 a.cand.q.rows)) := p.first
  have raw : Prints src (fun a : Entry d=>pair (bits a.cand.q.H)
      (pair (tally a.cand.q.target) (pair (mask a.cand.q.w 0) (records a.cand.q.rows)))) := q.second
  have size_ := raw.first.then_ (actual_card (fun a : Entry d=>a.cand.q.H))
  let parameters := fun a : Entry d => (![a.cand.q.target,a.cand.q.H.card] : Fin 2→ℕ)
  have params (j : Fin 2) : Prints src (fun a=>tally (parameters a j)) := by
    fin_cases j
    · exact raw.second.first
    · exact size_
  have cost : Prints src (fun a : Entry d=>tally (a.cand.q.target*(k+1)+(k-a.cand.q.H.card))) :=
    (Files.term src (by decide:2≤252) parameters params (scoreTerm k)).congr (fun a=>by
      simp [scoreTerm,Term.times_value,Term.plus,Term.minus,Term.eval,Bin.eval,parameters])
  have score : Prints src (fun a : Entry d=>tally (a.score k)) := by
    apply (choose b cost (constant src (tally ((k+1)*(k+1))))).congr
    intro a
    by_cases h:a.cand.violation <;> simp [Entry.score,h]
  have old := p.second.second.second
  have less : Prints src (fun a : Entry d=>[decide (a.score k<a.bestCost)]) := by
    apply ((score.both old).then_ (lessThan _ _)).congr
    intro a
    simp [tally]
  apply (choose less (p.second.first.both score) (p.second.second.first.both old)).congr
  intro a
  by_cases h:a.score k<a.bestCost <;> simp [Entry.result,h]

/-- One real first-min candidate test/update. The candidate is decoded
into physical masks by the maintained source seam; the classifier itself
reads and computes the violation, and the update retains the earliest tie. -/
theorem first_min_step (k d : ℕ) (D : Decider) (o : Fin D.k) :
    ∃ Z : Decider, ∃ r : Fin Z.k, ∃ C e : ℕ, ∀ a : Entry d, ∀ t W,
    FileCall.Returns D o (Fields.word a.cand.input) (Fields.word [decide a.cand.violation]) t W →
    let P := C*(a.input.length+2)^e
    ∃ u≤P+t, FileCall.Returns Z r (Fields.word a.input) (Fields.word (a.result k)) u (P+W) := by
  have prep : Prints (Entry.input (d:=d)) (fun a=>a.cand.input) := fst_ _ _
  exact callback prep (update_printer k d) D o

/-- No abstract callback remains in the single-candidate update. The
physical classifier computes the verdict from occupied input masks. -/
theorem actual_first_min (k d : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K b C c U e : ℕ, ∀ p : Entry d,
    let n := p.cand.q.rows.length
    let fee := fun j => A*((p.cand.q.tick j).input.length+1)^a
    let fixed := K*((p.cand.q.live 0).length+(p.cand.q.live n).length+1)^b
    let bundle := C*(p.cand.input.length+p.cand.scanResult.length+1)^c
    let overhead := U*(p.input.length+2)^e
    ∃ t≤overhead+bundle+fixed+Paper7.NativeDfsControl.Exchange.Controller.spent p.cand.q.live fee n,
      FileCall.Returns Z o (Fields.word p.input) (Fields.word (p.result k)) t
        (overhead+bundle+max fixed (Paper7.NativeDfsControl.Exchange.Controller.spaceAt p.cand.q.live fee n)) := by
  obtain ⟨D,o,A,a,K,b,C,c,scan⟩ := classify_candidate d
  obtain ⟨Z,out,U,e,cont⟩ := first_min_step k d D o
  refine ⟨Z,out,A,a,K,b,C,c,U,e,?_⟩
  intro p
  obtain ⟨v,hv,stage⟩ := scan p.cand
  obtain ⟨t,ht,ret⟩ := cont p v _ stage
  refine ⟨t,by omega,?_⟩
  simpa only [Nat.add_assoc] using ret

#print axioms actual_first_min#print axioms first_min_step
end ETHSharpOuter.SparseDfs.Flower



