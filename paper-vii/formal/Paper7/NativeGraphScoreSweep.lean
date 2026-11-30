import Paper7.NativeGraphScoreCounter
import Paper7.AlgebraPermissionExposedResponseRows

/-! For each candidate word, run the actual sample counter in its
own successive interval. Later candidates retain the complete table
of earlier candidate scores and the unchanged source state. -/
namespace Paper7.NativeGraphCounter
open WordSimulation.MultiTape CounterCode.Stmt.Emitter BooleanTree Interpreter Flat Public
open PermissionBareRecordRelation PermissionExposedCompactRank
attribute [local instance] Classical.propDecidable

def block (b n j:Term k):Term k:=b.plus ((workspace n).times j)
def slot (b n j:ℕ):ℕ:=b+width n*j
theorem at_block (b n j:Term k) (v:Fin k→ℕ):(block b n j).eval v=slot (b.eval v) (n.eval v) (j.eval v):=by
  simp only [block,slot,Term.plus,Term.eval,Bin.eval,Term.times_value,fee]

def sweep (words n b src:Term k) (p:Rel (k+2)):Family k:=
  .each words (count n.up (block b.up n.up index) src.up p)

noncomputable def observes (p:Rel (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool) (src cand i:ℕ):Bool:=
  decide (p.holds (extend (extend v cand) i) m src)

def Table (start samples words:ℕ) (scores:ℕ→ℕ) (m:ℤ→Bool):Prop:=
  ∀c<words,∀s≤samples,m (address (slot start samples c) samples s)=decide (s=scores c)

theorem swept (words n b src:Term k) (p:Rel (k+2)) (v:Fin k→ℕ) (m:ℤ→Bool)
    (safe:src.eval v≤b.eval v):
    let scores:=fun c=>rank (observes p v m (src.eval v) c) (n.eval v)
    let out:=rows 0 m ((sweep words n b src p).rows v)
    agree (b.eval v) out m ∧ Table (b.eval v) (n.eval v) (words.eval v) scores out:=by
  let N:=n.eval v;let B:=b.eval v;let S:=src.eval v
  let scores:=fun c=>rank (observes p v m S c) N
  let P:=fun j s=>agree B s m ∧ Table B N j scores s
  apply folded _ words v m P ⟨fun _ _=>rfl,fun c h=>False.elim (Nat.not_lt_zero c h)⟩
  intro j _ s prior
  let z:=extend v j;let b':=block b.up n.up index
  have base_:b'.eval z=slot B N j:=by rw [at_block,Term.lifted,Term.lifted,index_value]
  have min_:B≤slot B N j:=Nat.le_add_right ..
  have room:src.up.eval z≤b'.eval z:=by rw [Term.lifted,base_];exact safe.trans min_
  obtain ⟨old,yes⟩:=counted n.up b' src.up p z s room
  have same (i:ℕ):p.holds (extend z i) s (src.up.eval z) ↔ p.holds (extend z i) m S:=by
    rw [Term.lifted]
    have fr:=PermissionExposedResponseRows.freeze p src.up.up (extend (extend v j) i) m s
    simp only [Term.lifted] at fr
    exact fr (fun l hl=>prior.1 l (hl.trans_le safe))
  have flags:(fun i=>decide (p.holds (extend z i) s (src.up.eval z)))=observes p v m S j:=by
    funext i;apply Bool.eq_iff_iff.mpr;simpa only [observes,decide_eq_true_eq] using same i
  rw [flags,Term.lifted,base_] at yes
  rw [base_] at old
  refine ⟨fun i hi=>(old _ (hi.trans_le min_)).trans (prior.1 _ hi),?_⟩
  intro c hc r hr
  rcases Nat.lt_succ_iff_lt_or_eq.mp hc with lt|rfl
  · have fit:=inside (slot B N c) N r hr
    have before:slot B N c+width N≤slot B N j:=by
      have h:=Nat.mul_le_mul_left (width N) lt;rw [Nat.mul_succ] at h;unfold slot;omega
    exact (old _ (fit.trans_le before)).trans (prior.2 c lt r hr)
  · exact yes r hr

end Paper7.NativeGraphCounter
#print axioms Paper7.NativeGraphCounter.swept
