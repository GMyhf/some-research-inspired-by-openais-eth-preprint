import SharpFlowerScan

namespace ETHSharpOuter.SparseDfs.Flower
open Paper7 Paper7.NativeDfsControl
open Paper7.NativeDfsControl.Files
open Paper7.NativeDfsControl.Exchange.Controller
open Paper7.CircuitLanguages Paper7.CircuitLanguages.Preparation Paper7.ReductionLanguages

structure Query where
  n : ℕ
  H : Finset (Fin n)
  target : ℕ
  w : ℕ
  rows : List (Finset (Fin n))
  positive : 0<rows.length
  fits : rows.length<2^w

def Query.ok (q : Query) (C : Finset (Fin q.n)) : Bool := decide (q.H⊆C ∧ C.card=q.target)
def Query.hits (q : Query) (j : ℕ) := (q.rows.take j).countP q.ok
def Query.live (q : Query) (j : ℕ) := frame q.H q.target q.w (q.hits j) (q.rows.drop j)
def Query.end_ (q : Query) (j : ℕ) := decide (q.rows.length≤j)

def Query.tick (q : Query) (j : ℕ) : Tick :=
  if v : j<q.rows.length then
    ⟨⟨⟨q.n,q.H,q.rows[j]⟩,q.target,q.w,q.hits j⟩,q.rows.drop (j+1)⟩
  else ⟨⟨⟨q.n,q.H,∅⟩,q.target,q.w,q.hits j⟩,[]⟩

theorem events (q : Query) (j : ℕ) (hj : j<q.rows.length) :
    (q.tick j).input=false::q.live j ∧ (q.tick j).output=q.end_ (j+1)::q.live (j+1) := by
  let t := q.tick j
  have eq' : t=⟨⟨⟨q.n,q.H,q.rows[j]⟩,q.target,q.w,q.hits j⟩,q.rows.drop (j+1)⟩ := by
    simp only [t,Query.tick,dif_pos hj]
  have hit : t.a.hit ↔ q.ok q.rows[j] = true := by
    rw [eq']
    simp [ScoredRow.hit,Query.ok]
  have cnt : q.hits (j+1)=q.hits j+(if t.a.hit then 1 else 0) := by
    unfold Query.hits
    rw [List.take_succ_eq_append_getElem hj,List.countP_append,List.countP_singleton]
    by_cases has : t.a.hit
    · simp [has,hit.mp has]
    · have f : q.ok q.rows[j] = false := by
        cases g : q.ok q.rows[j]
        · rfl
        · exact (has (hit.mpr g)).elim
      simp [has,f]
  have bound : q.hits (j+1)<2^q.w := by
    have h : (q.rows.take (j+1)).length≤q.rows.length := by simp [List.length_take]
    exact (List.countP_le_length.trans h).trans_lt q.fits
  have cnt' : t.result=q.hits (j+1) := by
    unfold Tick.result
    rw [show t.a.width=q.w by rw [eq'],show t.a.prev=q.hits j by rw [eq']]
    by_cases yes : t.a.hit
    · rw [if_pos yes,show q.hits j+1=q.hits (j+1) by simp [cnt,yes],Nat.mod_eq_of_lt bound]
    · rw [if_neg yes]
      simp [cnt,yes]
  have stop : t.tail_.isEmpty=q.end_ (j+1) := by
    rw [eq']
    change (q.rows.drop (j+1)).isEmpty=decide (q.rows.length≤j+1)
    rw [Bool.eq_iff_iff,List.isEmpty_iff,decide_eq_true_eq,List.drop_eq_nil_iff]
  constructor
  · change t.input=false::q.live j
    rw [eq',Tick.input,Query.live,List.drop_eq_getElem_cons hj]
  · change t.output=q.end_ (j+1)::q.live (j+1)
    rw [Tick.output,cnt',stop,eq']
    rfl
/-- An actual bare-word scan of the complete clause list for one heart and
width. The returned low word is the exact incidence count, not merely a
residue, under the explicit fit condition. -/
theorem count_heart :
    ∃ Z : Decider, ∃ o : Fin Z.k, ∃ A a K k : ℕ, ∀ q : Query,
    let n := q.rows.length
    let fee := fun j => A*((q.tick j).input.length+1)^a
    let fixed := K*((q.live 0).length+(q.live n).length+1)^k
    ∃ t≤fixed+spent q.live fee n,
      FileCall.Returns Z o (Fields.word (frame q.H q.target q.w 0 q.rows))
        (Fields.word (frame q.H q.target q.w (q.rows.countP q.ok) [])) t
        (max fixed (spaceAt q.live fee n)) := by
  obtain ⟨Z,o,A,a,K,k,go⟩ := scan_controller
  refine ⟨Z,o,A,a,K,k,?_⟩
  intro q
  have zero : q.end_ 0=false := by
    have positive:=q.positive
    exact decide_eq_false (by omega : ¬q.rows.length≤0)
  have end_ : q.end_ q.rows.length=true := by simp [Query.end_]
  obtain ⟨t,ht,ret⟩ := go q.rows.length q.live q.tick q.end_ zero end_ (fun j hj=>
    ⟨by simp [Query.end_,Nat.not_le.mpr hj],events q j hj⟩)
  have start : q.live 0=frame q.H q.target q.w 0 q.rows := rfl
  have finish : q.live q.rows.length=frame q.H q.target q.w (q.rows.countP q.ok) [] := by
    simp [Query.live,Query.hits]
  refine ⟨t,ht,?_⟩
  exact congrArg Fields.word start ▸ congrArg Fields.word finish ▸ ret

#print axioms count_heart
end ETHSharpOuter.SparseDfs.Flower


