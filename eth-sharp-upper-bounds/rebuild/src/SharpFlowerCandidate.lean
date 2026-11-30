import SharpFlowerIncidences
import SharpFlowerThreshold

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.NativeDfsLeaf.MaskFile (mask)
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure Candidate (d : ℕ) where
  q : Query
  M : ℕ
  gap : q.target - q.H.card = d
  power_fit : M^d<2^q.w

def Candidate.input {d : ℕ} (c : Candidate d) : Word :=
  pair (tally c.M) (frame c.q.H c.q.target c.q.w 0 c.q.rows)

def Candidate.scanResult {d : ℕ} (c : Candidate d) : Word :=
  frame c.q.H c.q.target c.q.w (c.q.rows.countP c.q.ok) []

def Candidate.violation {d : ℕ} (c : Candidate d) : Prop :=
  c.q.H.Nonempty ∧ c.q.H.card<c.q.target ∧ c.M^(c.q.target-c.q.H.card)≤c.q.rows.countP c.q.ok

instance {d : ℕ} (c : Candidate d) : Decidable c.violation :=
  inferInstanceAs (Decidable (c.q.H.Nonempty ∧ c.q.H.card<c.q.target ∧ c.M^(c.q.target-c.q.H.card)≤c.q.rows.countP c.q.ok))

theorem issued_candidate (d : ℕ) :
    Prints (fun c : Candidate d=>pair c.scanResult c.input) (fun c=>[decide c.violation]) := by
  classical
  let src := fun c : Candidate d=>pair c.scanResult c.input
  have ret : Prints src (fun c : Candidate d=>pair (bits c.q.H)
      (pair (tally c.q.target) (pair (mask c.q.w (c.q.rows.countP c.q.ok)) []))) := fst_ _ _
  have raw : Prints src (fun c : Candidate d=>pair (tally c.M)
      (frame c.q.H c.q.target c.q.w 0 c.q.rows)) := snd_ _ _
  have hrt := ret.first
  have cnt := ret.second.second.first
  have tc := ret.second.first
  let term := fun c : Candidate d=>tally c.q.H.card
  have hc : Prints src term := hrt.then_ (actual_card (fun c : Candidate d=>c.q.H))
  let v : Candidate d→Threshold d := fun c =>
    ⟨c.M,c.q.w,c.q.rows.countP c.q.ok,List.countP_le_length.trans_lt c.q.fits,c.power_fit⟩
  have enough : Prints src (fun c : Candidate d=>[decide (c.M^d≤c.q.rows.countP c.q.ok)]) :=
    (raw.first.both cnt).then_ ((actual_threshold d).reindex v)
  have proper : Prints src (fun c : Candidate d=>[decide (c.q.H.card<c.q.target)]) :=
    ((hc.both tc).then_ (lessThan term (fun c=>tally c.q.target))).congr (fun c=>by simp [term,tally])
  have full := Paper7.NativeDfsLeaf.MaskFile.choose proper enough (constant src [false])
  apply (hc.ifEmpty (constant src [false]) full).congr
  intro c
  rw [show (term c).length=c.q.H.card by simp [term,tally]]
  by_cases a:c.q.H.Nonempty
  · have nz : c.q.H.card≠0 := (Finset.card_pos.mpr a).ne'
    by_cases b:c.q.H.card<c.q.target <;> by_cases p:c.M^d≤c.q.rows.countP c.q.ok <;>
      simp [Candidate.violation,c.gap,a,nz,b,p]
  · have z : c.q.H.card=0 := Nat.eq_zero_of_not_pos (fun h=>a (Finset.card_pos.mp h))
    simp [Candidate.violation,a,z]
/-- Actual per-candidate classifier: the incidence count is computed from
raw tuples, then the powered threshold and legality tests actually execute. -/
theorem classify_candidate (d : ℕ) :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K k C e : ℕ, ∀ p : Candidate d,
    let n := p.q.rows.length
    let fee := fun j => A*((p.q.tick j).input.length+1)^a
    let fixed := K*((p.q.live 0).length+(p.q.live n).length+1)^k
    let bundle := C*(p.input.length+p.scanResult.length+1)^e
    ∃ t≤bundle+fixed+spent p.q.live fee n,
      FileCall.Returns Z o (Fields.word p.input) (Fields.word [decide p.violation]) t
        (bundle+max fixed (spaceAt p.q.live fee n)) := by
  obtain ⟨D,o,A,a,K,k,scan⟩ := count_heart
  obtain ⟨Z,r,C,e,whole⟩ := callback (snd_ (fun p : Candidate d=>tally p.M)
    (fun p=>frame p.q.H p.q.target p.q.w 0 p.q.rows)) (issued_candidate d) D o
  refine ⟨Z,r,A,a,K,k,C,e,?_⟩
  intro p
  obtain ⟨z,hz,res⟩ := scan p.q
  obtain ⟨t,ht,ans⟩ := whole p z _ res
  change t ≤ C*(p.input.length+p.scanResult.length+1)^e+z at ht
  exact ⟨t,by omega,ans⟩

theorem incidence_matches_finite_query (q : Query) (unique : q.rows.Nodup) :
    q.rows.countP q.ok = (q.rows.toFinset.filter (fun C=>q.H⊆C ∧ C.card=q.target)).card := by
  rw [List.countP_eq_length_filter,←List.toFinset_card_of_nodup (unique.filter q.ok),
    List.toFinset_filter]
  simp only [Query.ok,decide_eq_true_eq]
#print axioms classify_candidate
end ETHSharpOuter.SparseDfs.Flower


