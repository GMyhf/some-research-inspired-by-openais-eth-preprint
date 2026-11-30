import SharpFlowerRankToFirstMin
import Paper7.NativeDfsStateOriginal

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl Paper7.NativeDfsControl.Files Paper7.NativeDfsControl.Routines
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages
open Paper7.WordSimulation.MultiTape CounterCode.Stmt.Emitter
open Paper7.NativeDfsLeaf.MaskFile (mask)

structure ScanStep (k : ℕ) where
  r : RankedMask k
  rank_eq : r.entry.2.rank = tally (r.entry.2.cand.q.target*(r.entry.2.cand.q.n+1)^k+r.code)

def ScanStep.body {k : ℕ} (s : ScanStep k) : Word :=
  let q := s.r.entry.2.cand.q
  pair (tally q.n) (pair (tally s.r.entry.2.cand.M) (pair (mask q.w 0) (records q.rows)))

def ScanStep.pos {k : ℕ} (s : ScanStep k) : Position :=
  let q := s.r.entry.2.cand.q
  ⟨q.target,s.r.code,(q.n+1)^k,s.body,Nat.pow_pos (by omega),s.r.ok⟩

def ScanStep.old {k : ℕ} (s : ScanStep k) : Word :=
  pair s.r.entry.2.bestRank (tally s.r.entry.2.bestCost)

def ScanStep.state {k : ℕ} (s : ScanStep k) : Word := pair s.pos.input s.old

def ScanStep.after_ {k : ℕ} (s : ScanStep k) : Word :=
  decide (k<s.pos.next.width)::pair s.pos.next.input (mixedResult k s.r.entry)

theorem scan_request (k : ℕ) :
    Prints (fun s : ScanStep k => false::s.state) (fun s=>s.r.input) := by
  let source := fun s : ScanStep k=>false::s.state
  have st : Prints source (fun s=>s.state) := dropOne _ _
  have a : Prints source (fun s=>s.pos.input) := st.first
  have target : Prints source (fun s=>tally s.pos.width) := a.first
  have code : Prints source (fun s=>tally s.pos.code) := a.second.first
  have cap : Prints source (fun s=>tally s.pos.radixPower) := a.second.second.first
  have body : Prints source (fun s=>s.body) := a.second.second.second
  let v := fun s : ScanStep k => (![s.pos.width,s.pos.radixPower,s.pos.code] : Fin 3→ℕ)
  have f (j : Fin 3) : Prints source (fun s=>tally (v s j)) := by
    fin_cases j
    · exact target
    · exact cap
    · exact code
  have rank : Prints source (fun s=>s.r.entry.2.rank) := by
    apply (Files.term source (by decide : 3≤252) v f
      (((Term.var 0).times (Term.var 1)).plus (Term.var 2))).congr
    intro s
    rw [s.rank_eq]
    simp only [Term.plus,Term.eval,Bin.eval,Term.times_value]; rfl
  exact (code.both body.first).both
    (body.second.first.both ((target.both body.second.second).both (rank.both st.second)))

theorem scan_after (k : ℕ) :
    Prints (fun s : ScanStep k => pair (mixedResult k s.r.entry) (false::s.state)) ScanStep.after_ := by
  let source := fun s : ScanStep k=>pair (mixedResult k s.r.entry) (false::s.state)
  have sel : Prints source (fun s=>mixedResult k s.r.entry) := fst_ _ _
  have old : Prints source (fun s=>false::s.state) := snd_ _ _
  have st : Prints source (fun s=>s.state) := old.then_ (dropOne _ _)
  have p : Prints source (fun s=>s.pos.input) := st.first
  have q := p.then_ (actual_next_position.reindex ScanStep.pos)
  have f : Prints source (fun s=>[decide (k<s.pos.next.width)]) := by
    apply (((constant source (tally k)).both q.first).then_ (lessThan _ _)).congr
    intro s
    simp [tally]
  exact f.append (q.both sel)

/-- One actual ordered scan transition. The numeric rank is computed on
the ordinary tape, the authentic mask+first-min call is made once, and
after the call the retained normalized rows are copied unchanged while
the numeric cursor advances. -/
theorem actual_scan_step (k : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ C e : ℕ, ∃ T W : ScanStep k→ℕ,
    ∀ s : ScanStep k,
      let P := C*((false::s.state).length+(mixedResult k s.r.entry).length+1)^e
      ∃ t≤P+T s, FileCall.Returns Z o (Fields.word (false::s.state))
        (Fields.word s.after_) t (P+W s) := by
  obtain ⟨D,A,a,B,b,C,c,time,space,runs⟩ := actual_rank_to_first_min k
  let T (s : ScanStep k) :=
    C*(s.r.input.length+1)^c+1+A*(s.r.entry.2.input.length+1)^a+1+
      B*(s.r.entry.2.input.length+1)^b+time s.r.entry
  let W (s : ScanStep k) := max (C*(s.r.input.length+1)^c)
    (max (A*(s.r.entry.2.input.length+1)^a) (B*(s.r.entry.2.input.length+1)^b+space s.r.entry))
  obtain ⟨Z,o,B',b',run_⟩ := callback (scan_request k) (scan_after k) D.device D.out
  refine ⟨Z,o,B',b',T,W,?_⟩
  intro s
  obtain ⟨t,ht,ret⟩ := runs s.r
  obtain ⟨u,hu,out⟩ := run_ s t (W s) ret
  exact ⟨u,by dsimp only [T]; omega,out⟩

#print axioms actual_scan_step
end ETHSharpOuter.SparseDfs.Flower

